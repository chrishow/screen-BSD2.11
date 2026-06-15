/* Copyright (c) 1987, Oliver Laumann, Technical University of Berlin.
 * Not derived from licensed software.
 *
 * Permission is granted to freely use, copy, modify, and redistribute
 * this software, provided that no attempt is made to gain profit from it,
 * the author is not construed to be liable for any results of using the
 * software, alterations are clearly marked as such, and this notice is
 * not modified.
 *
 * BSD2.11 port by Chris How 2026
 */

static char ScreenVersion[] = "screen 1.1b-BSD2.11 20-Mar-87/15-Jun-26";

#include <stdio.h>
#include <sgtty.h>
#include <fcntl.h>
#include <signal.h>
#include <errno.h>
#include <ctype.h>
#include <sys/types.h>
#include <sys/time.h>
#include <sys/wait.h>
#include <sys/socket.h>
#include <sys/un.h>
#include <sys/stat.h>
#include <sys/dir.h>
#include "screen.h"

#ifndef FD_SET
/* Fallback for very old systems that do not define fd_set macros. */
typedef long fd_mask;
typedef struct
{
    fd_mask fds_bits[1];
} fd_set;
#define FD_ZERO(p) ((p)->fds_bits[0] = 0)
#define FD_SET(n, p) ((p)->fds_bits[0] |= (1L << (n)))
#define FD_ISSET(n, p) ((p)->fds_bits[0] & (1L << (n)))
#endif

#define MAXWIN 10
#define MAXARGS 64
#define MAXLINE 1024
#define MSGWAIT 5

/* Set to 1 to enable /tmp/screen.log diagnostics. */
#define SCREEN_DEBUG_LOG 0

#define DEFAULT_SHELL "/bin/sh"

#define Ctrl(c) ((c) & 037)

#define PtyProto "/dev/ptyXY"
#define TtyProto "/dev/ttyXY"

#if SCREEN_DEBUG_LOG
void debug_log(msg) char *msg;
{
    FILE *fp;
    fp = fopen("/tmp/screen.log", "a");
    if (fp != NULL)
    {
        fprintf(fp, "[PID %d] %s\n", getpid(), msg);
        fflush(fp);
        fclose(fp);
    }
}
#else
#define debug_log(msg) ((void)0)
#endif

extern char *blank, Term[], **environ;
extern rows, cols;
extern status;
extern time_t TimeDisplayed;
extern char AnsiVersion[];
extern short ospeed;
extern errno;
extern sys_nerr;

/* Standard UNIX error numbers mapping */
char *sys_errlist[] = {
    "Success",                   /* 0 */
    "Not superuser",             /* 1 */
    "No such file or directory", /* 2 */
    "No such process",           /* 3 */
    "Interrupted system call",   /* 4 */
    "I/O error",                 /* 5 */
    "No such device or address", /* 6 */
    "Arg list too long",         /* 7 */
    "Exec format error",         /* 8 */
    "Bad file number",           /* 9 */
    "No children",               /* 10 */
    "No more processes",         /* 11 */
    "Not enough core",           /* 12 */
    "Permission denied"          /* 13 */
};
int sys_nerr = 14;

extern char *rindex(), *malloc(), *getenv(), *MakeTermcap(), *ttyname();
static SigChld();
static char *Filename(), **SaveArgs();
static EnsureSockDir(), CheckSockNameForAttach();
static ListSessions(), FindOnlySession(), WipeSessions();
static SendAttachMsg(), ExecAttach(), DetachTerm();
static SessionAlive();
static HasOtherWindow();

static char PtyName[32], TtyName[32];
static char *ShellProg;
static char *ShellArgs[2];
static char inbuf[IOSIZE];
static inlen;
static ESCseen;
static GotSignal;
static char SockPath[512];
static char SockDir[] = ".screen";
static char *SockName;
static char *NewEnv[MAXARGS];
static char Esc = Ctrl('a');
static char MetaEsc = 'a';
static char *home;
static HasWindow;
int Attached = 1;
static AttachSock = -1;

struct mode
{
    struct sgttyb m_ttyb;
    struct tchars m_tchars;
    struct ltchars m_ltchars;
    int m_ldisc;
    int m_lmode;
} OldMode, NewMode;

static struct win *curr, *other;
static CurrNum, OtherNum;
static struct win *wtab[MAXWIN];

#define MSG_CREATE 0
#define MSG_ERROR 1
#define MSG_ATTACH 2
#define MSG_ATTACH_OK 3

struct msg
{
    int type;
    union
    {
        struct
        {
            int aflag;
            int nargs;
            char line[MAXLINE];
        } create;
        char message[MAXLINE];
    } m;
};

#define KEY_IGNORE 0
#define KEY_HARDCOPY 1
#define KEY_SUSPEND 2
#define KEY_SHELL 3
#define KEY_NEXT 4
#define KEY_PREV 5
#define KEY_KILL 6
#define KEY_REDISPLAY 7
#define KEY_WINDOWS 8
#define KEY_VERSION 9
#define KEY_OTHER 10
#define KEY_0 11
#define KEY_1 12
#define KEY_2 13
#define KEY_3 14
#define KEY_4 15
#define KEY_5 16
#define KEY_6 17
#define KEY_7 18
#define KEY_8 19
#define KEY_9 20
#define KEY_CREATE 21
#define KEY_DETACH 22

struct key
{
    int type;
    char **args;
} ktab[256];

char *KeyNames[] = {
    "hardcopy", "suspend", "shell", "next", "prev", "kill", "redisplay",
    "windows", "version", "other", "select0", "select1", "select2", "select3",
    "select4", "select5", "select6", "select7", "select8", "select9", "detach",
    0};

main(ac, av) char **av;
{
    register n, len;
    register struct win **pp, *p;
    char *ap;
    char *attach_name = 0;
    int s;
    fd_set r;
    fd_set w;
    fd_set x;
    int aflag = 0;
    int mode = 0;
    struct timeval tv;
    time_t now;
    char buf[IOSIZE], *myname = (ac == 0) ? "screen" : av[0];
    char rc[256];

    struct timeval *timeout_ptr;
    int max_fd;
    int i;

    debug_log("=== SCREEN STARTUP ===");

    /* Locate where it sets up sockets and loops */
    debug_log("Attempting socket/terminal initialization...");

    while (--ac)
    {
        ap = *++av;
        if (strcmp(ap, "-c") == 0)
        {
            if (ac < 2 || mode)
                goto help;
            mode = 1;
            CheckSockName(1);
            s = MakeClientSocket();
            SendCreateMsg(s, ac, av, aflag);
            close(s);
            exit(0);
        }
        else if (strcmp(ap, "-ls") == 0)
        {
            if (mode)
                goto help;
            mode = 2;
        }
        else if (strcmp(ap, "-r") == 0)
        {
            if (mode)
                goto help;
            mode = 3;
            if (ac > 1 && av[1][0] != '-')
            {
                attach_name = *++av;
                --ac;
            }
        }
        else if (strcmp(ap, "-wipe") == 0)
        {
            if (mode)
                goto help;
            mode = 4;
        }
        else if (strcmp(ap, "-a") == 0)
        {
            aflag = 1;
        }
        else if (ap[0] == '-' && ap[1] == 'e')
        {
            if (ap[2])
            {
                ap += 2;
            }
            else
            {
                if (--ac == 0)
                    goto help;
                ap = *++av;
            }
            if (strlen(ap) != 2)
                Msg(0, "Two characters are required with -e option.");
            Esc = ap[0];
            MetaEsc = ap[1];
        }
        else
        {
        help:
            Msg(0, "Use: %s [-a] [-exy] [-c cmd args] [-ls] [-r [session]] [-wipe]", myname);
        }
    }

    if (mode == 2)
    {
        ListSessions();
        exit(0);
    }
    if (mode == 3)
    {
        struct msg m;
        int nread;
        char *tp;

        CheckSockNameForAttach(attach_name);
        s = MakeClientSocket();
        if ((tp = ttyname(0)) == 0 || *tp == '\0')
            Msg(0, "screen -r must run on a tty.");
        SendAttachMsg(s, tp);
        if (read(s, &m, sizeof(m)) != sizeof(m))
            Msg(errno, "read");
        if (m.type == MSG_ERROR)
        {
            close(s);
            Msg(0, "%s", m.m.message);
        }
        if (m.type != MSG_ATTACH_OK)
        {
            close(s);
            Msg(0, "Invalid reply from server.");
        }
        while ((nread = read(s, &m, sizeof(m))) > 0)
            ;
        close(s);
        exit(0);
    }
    if (mode == 4)
    {
        WipeSessions();
        exit(0);
    }

    if ((ShellProg = getenv("SHELL")) == 0)
        ShellProg = DEFAULT_SHELL;
    ShellArgs[0] = ShellProg;
    CheckSockName(0);
    s = MakeServerSocket();
    InitTerm();
    MakeNewEnv();
    GetTTY(0, &OldMode);
    ospeed = (short)OldMode.m_ttyb.sg_ospeed;
    InitKeytab();
    sprintf(rc, "%.*s/.screenrc", 245, home);
    ReadRc(rc);
    if ((n = MakeWindow(ShellProg, ShellArgs, aflag, 0)) == -1)
    {
        SetTTY(0, &OldMode);
        FinitTerm();
        exit(1);
    }
    SetCurrWindow(n);
    HasWindow = 1;
    SetMode(&OldMode, &NewMode);
    SetTTY(0, &NewMode);
    signal(SIGCHLD, SigChld);
    tv.tv_usec = 0;
    while (1)
    {
        int windows_gone = 0;

        if (Attached && status)
        {
            time(&now);
            if (now - TimeDisplayed < MSGWAIT)
            {
                tv.tv_sec = MSGWAIT - (now - TimeDisplayed);
            }
            else
                RemoveStatus(curr);
        }
        FD_ZERO(&r);
        FD_ZERO(&w);
        FD_ZERO(&x);
        if (Attached && !inlen)
            FD_SET(0, &r);
        for (pp = wtab; pp < wtab + MAXWIN; ++pp)
        {
            if (!(p = *pp))
                continue;
            if ((*pp)->active && status)
                continue;
            if ((*pp)->outlen > 0)
                continue;
            FD_SET((*pp)->ptyfd, &r);
        }
        FD_SET(s, &r);
        fflush(stdout);

        /* Keep select(2) setup simple: highest descriptor plus one. */
        max_fd = s;
        if (max_fd < 0)
            max_fd = 0;
        for (pp = wtab; pp < wtab + MAXWIN; ++pp)
        {
            if (!(p = *pp))
                continue;
            if (p->ptyfd > max_fd)
                max_fd = p->ptyfd;
        }
        max_fd += 1;

        if (status)
        {
            timeout_ptr = &tv;
        }
        else
        {
            timeout_ptr = (struct timeval *)0;
        }

        /* 2. Pass the simplified variables to select */
        {
            char buf[64];
            sprintf(buf, "Main Loop: Calling select() with max_fd = %d", max_fd);
            debug_log(buf);
        }
        if (select(max_fd, &r, &w, &x, timeout_ptr) == -1)
        {
            debug_log("select() returned -1 (ERROR)");
            if (errno == EINTR)
                continue;
            HasWindow = 0;
            Msg(errno, "select");
            /*NOTREACHED*/
        }
        debug_log("select() woke up successfully! Processing descriptors...");

        if (GotSignal && !status)
        {
            SigHandler();
            continue;
        }
        if (FD_ISSET(s, &r))
        {
            debug_log("LOOP: Server socket 's' has activity");
            if (Attached)
                RemoveStatus(curr);
            ReceiveMsg(s);
        }
        if (Attached && FD_ISSET(0, &r))
        {
            debug_log("LOOP: Standard input has activity");
            RemoveStatus(curr);
            if (ESCseen)
            {
                inbuf[0] = Esc;
                inlen = read(0, inbuf + 1, IOSIZE - 1) + 1;
                ESCseen = 0;
            }
            else
            {
                inlen = read(0, inbuf, IOSIZE);
            }
            if (inlen > 0)
            {
                inlen = ProcessInput(inbuf, inlen);
                {
                    char ilog[96];
                    sprintf(ilog, "LOOP: Post-ProcessInput inlen=%d curr->ptyfd=%d", inlen, curr->ptyfd);
                    debug_log(ilog);
                }
            }
        }
        if (GotSignal && !status)
        {
            SigHandler();
            continue;
        }
        for (pp = wtab; pp < wtab + MAXWIN; ++pp)
        {
            if (!(p = *pp))
                continue;
            if (p->outlen)
            {
                WriteString(p, p->outbuf, p->outlen);
            }
            else if (FD_ISSET(p->ptyfd, &r))
            {
                if ((len = read(p->ptyfd, buf, IOSIZE)) == -1)
                {
                    if (errno == EWOULDBLOCK)
                        len = 0;
                }
                if (len > 0)
                    WriteString(p, buf, len);
                else if (len == 0)
                {
                    if (p == curr)
                        curr = 0;
                    if (p == other)
                        other = 0;
                    FreeWindow(p);
                    *pp = 0;
                    windows_gone = 1;
                }
            }
        }
        if (windows_gone)
        {
            CheckWindows();
            continue;
        }
        if (GotSignal && !status)
        {
            SigHandler();
            continue;
        }
        if (inlen > 0)
        {
            debug_log("LOOP: Attempting to write pending keyboard data to PTY...");
            if ((len = write(curr->ptyfd, inbuf, inlen)) > 0)
            {
                char wlog[64];
                sprintf(wlog, "LOOP: Successfully wrote %d bytes to PTY.", len);
                debug_log(wlog);

                inlen -= len;
                if (inlen > 0)
                    bcopy(inbuf + len, inbuf, inlen);
            }
            else
            {
                char elog[64];
                sprintf(elog, "LOOP: ERR: PTY write failed! errno = %d", errno);
                debug_log(elog);

                /* Real vintage panic safety: if write fails, don't choke forever */
                if (len < 0 && errno != EWOULDBLOCK)
                {
                    inlen = 0;
                }
            }
        }
        if (GotSignal && !status)
            SigHandler();
    }
    /*NOTREACHED*/
}

static SigHandler()
{
    while (GotSignal)
    {
        GotSignal = 0;
        DoWait();
    }
}

static SigChld()
{
    GotSignal = 1;
}

static DoWait()
{
    register pid;
    register struct win **pp;
    union wait wstat;
    char logbuf[128];

    debug_log("Entering DoWait()...");

    while ((pid = wait3(&wstat, WNOHANG | WUNTRACED, NULL)) > 0)
    {
        sprintf(logbuf, "DoWait: Caught activity from child PID %d", pid);
        debug_log(logbuf);

        for (pp = wtab; pp < wtab + MAXWIN; ++pp)
        {
            if (*pp && pid == (*pp)->wpid)
            {
                sprintf(logbuf, "DoWait: Matching window found at slot ID %d", (int)(pp - wtab));
                debug_log(logbuf);

                if (WIFSTOPPED(wstat))
                {
                    sprintf(logbuf, "DoWait: Child PID %d was STOPPED (signal %d). Sending SIGCONT...",
                            pid, wstat.w_stopval);
                    debug_log(logbuf);

                    kill((*pp)->wpid, SIGCONT);
                }
                else
                {
                    sprintf(logbuf, "DoWait: Child PID %d EXITED or was KILLED (status %d). Cleaning up window...",
                            pid, wstat.w_retcode);
                    debug_log(logbuf);

                    if (*pp == curr)
                    {
                        debug_log("DoWait: Dead window was the 'curr' active window.");
                        curr = 0;
                    }
                    if (*pp == other)
                    {
                        debug_log("DoWait: Dead window was the 'other' window.");
                        other = 0;
                    }
                    FreeWindow(*pp);
                    *pp = 0;
                }
            }
        }
    }

    debug_log("DoWait: Calling CheckWindows()...");
    CheckWindows();
    debug_log("Exiting DoWait().");
}

static CheckWindows()
{
    register struct win **pp;

    /* If the current window disappeared and the "other" window is still
     * there, switch to the "other" window, else switch to the window
     * with the lowest index.
     * If there current window is still there, but the "other" window
     * vanished, "SetCurrWindow" is called in order to assign a new value
     * to "other".
     * If no window is alive at all, exit.
     */
    if (!curr && other)
    {
        if (OtherNum >= 0 && OtherNum < MAXWIN && wtab[OtherNum])
        {
            SwitchWindow(OtherNum);
            return;
        }
        other = 0;
    }
    if (curr && !other)
    {
        SetCurrWindow(CurrNum);
        return;
    }
    for (pp = wtab; pp < wtab + MAXWIN; ++pp)
    {
        if (*pp)
        {
            if (!curr)
                SwitchWindow(pp - wtab);
            return;
        }
    }
    SetTTY(0, &OldMode);
    FinitTerm();
    exit(0);
}

InitKeytab()
{
    register i;

    ktab['h'].type = ktab[Ctrl('h')].type = KEY_HARDCOPY;
    ktab['z'].type = ktab[Ctrl('z')].type = KEY_SUSPEND;
    ktab['c'].type = ktab[Ctrl('c')].type = KEY_SHELL;
    ktab[' '].type = ktab[Ctrl(' ')].type =
        ktab['n'].type = ktab[Ctrl('n')].type = KEY_NEXT;
    ktab['-'].type = ktab['p'].type = ktab[Ctrl('p')].type = KEY_PREV;
    ktab['k'].type = ktab[Ctrl('k')].type = KEY_KILL;
    ktab['l'].type = ktab[Ctrl('l')].type = KEY_REDISPLAY;
    ktab['w'].type = ktab[Ctrl('w')].type = KEY_WINDOWS;
    ktab['v'].type = ktab[Ctrl('v')].type = KEY_VERSION;
    ktab['d'].type = ktab[Ctrl('d')].type = KEY_DETACH;
    ktab[Esc].type = KEY_OTHER;
    for (i = 0; i <= 9; i++)
        ktab[i + '0'].type = KEY_0 + i;
}

static ProcessInput(buf, len) char *buf;
{
    register n, k;
    register char *s, *p;

    for (s = p = buf; len > 0; len--, s++)
    {
        if (*s == Esc)
        {
            if (len > 1)
            {
                len--;
                s++;
                k = ktab[*s].type;
                if (*s == MetaEsc)
                {
                    *p++ = Esc;
                }
                else if (k >= KEY_0 && k <= KEY_9)
                {
                    p = buf;
                    SwitchWindow(k - KEY_0);
                }
                else
                    switch (ktab[*s].type)
                    {
                    case KEY_HARDCOPY:
                        p = buf;
                        DumpWindow();
                        break;
                    case KEY_SUSPEND:
                        p = buf;
                        SetTTY(0, &OldMode);
                        FinitTerm();
                        kill(getpid(), SIGTSTP);
                        SetTTY(0, &NewMode);
                        Activate(wtab[CurrNum]);
                        break;
                    case KEY_SHELL:
                        p = buf;
                        if ((n = MakeWindow(ShellProg, ShellArgs, 0, 0)) != -1)
                            SwitchWindow(n);
                        break;
                    case KEY_NEXT:
                        p = buf;
                        if (HasOtherWindow())
                            SwitchWindow(NextWindow());
                        else
                            Msg(0, "No other window.");
                        break;
                    case KEY_PREV:
                        p = buf;
                        if (HasOtherWindow())
                            SwitchWindow(PreviousWindow());
                        else
                            Msg(0, "No other window.");
                        break;
                    case KEY_KILL:
                        p = buf;
                        FreeWindow(wtab[CurrNum]);
                        if (other == curr)
                            other = 0;
                        curr = wtab[CurrNum] = 0;
                        CheckWindows();
                        break;
                    case KEY_REDISPLAY:
                        p = buf;
                        Activate(wtab[CurrNum]);
                        break;
                    case KEY_WINDOWS:
                        p = buf;
                        ShowWindows();
                        break;
                    case KEY_VERSION:
                        p = buf;
                        Msg(0, "%s %s", ScreenVersion, AnsiVersion);
                        break;
                    case KEY_DETACH:
                        p = buf;
                        DetachTerm();
                        break;
                    case KEY_OTHER:
                        p = buf;
                        if (HasOtherWindow())
                            SwitchWindow(OtherNum);
                        else
                            Msg(0, "No other window.");
                        break;
                    case KEY_CREATE:
                        p = buf;
                        if ((n = MakeWindow(ktab[*s].args[0], ktab[*s].args,
                                            0, 0)) != -1)
                            SwitchWindow(n);
                        break;
                    }
            }
            else
                ESCseen = 1;
        }
        else
            *p++ = *s;
    }
    return p - buf;
}

static SwitchWindow(n)
{
    if (!wtab[n])
        return;
    SetCurrWindow(n);
    Activate(wtab[n]);
}

static SetCurrWindow(n)
{
    /*
     * If we come from another window, this window becomes the
     * "other" window:
     */
    if (curr)
    {
        curr->active = 0;
        other = curr;
        OtherNum = CurrNum;
    }
    CurrNum = n;
    curr = wtab[n];
    curr->active = 1;
    /*
     * If the "other" window is currently undefined (at program start
     * or because it has died), or if the "other" window is equal to the
     * one just selected, we try to find a new one:
     */
    if (other == 0 || other == curr)
    {
        OtherNum = NextWindow();
        other = wtab[OtherNum];
    }
}

static NextWindow()
{
    register struct win **pp;

    for (pp = wtab + CurrNum + 1; pp != wtab + CurrNum; ++pp)
    {
        if (pp == wtab + MAXWIN)
            pp = wtab;
        if (*pp)
            break;
    }
    return pp - wtab;
}

static PreviousWindow()
{
    register struct win **pp;

    for (pp = wtab + CurrNum - 1; pp != wtab + CurrNum; --pp)
    {
        if (pp < wtab)
            pp = wtab + MAXWIN - 1;
        if (*pp)
            break;
    }
    return pp - wtab;
}

static HasOtherWindow()
{
    register struct win **pp;

    for (pp = wtab; pp < wtab + MAXWIN; ++pp)
        if (*pp && *pp != curr)
            return 1;
    return 0;
}

static FreeWindow(wp) struct win *wp;
{
    register i;

    close(wp->ptyfd);
    for (i = 0; i < rows; ++i)
    {
        free(wp->image[i]);
        free(wp->attr[i]);
    }
    free(wp->image);
    free(wp->attr);
    free(wp);
}

static MakeWindow(prog, args, aflag, StartAt) char *prog, **args;
{
    register struct win **pp, *p;
    register char **cp;
    register n, f;
    int tf;
    int mypid;
    char ebuf[10];

    pp = wtab + StartAt;
    do
    {
        if (*pp == 0)
            break;
        if (++pp == wtab + MAXWIN)
            pp = wtab;
    } while (pp != wtab + StartAt);
    if (*pp)
    {
        Msg(0, "No more windows.");
        return -1;
    }
    n = pp - wtab;
    if ((f = OpenPTY()) == -1)
    {
        Msg(0, "No more PTYs.");
        return -1;
    }
    fcntl(f, F_SETFL, FNDELAY);
    if ((p = *pp = (struct win *)malloc(sizeof(struct win))) == 0)
    {
    nomem:
        Msg(0, "Out of memory.");
        return -1;
    }
    if ((p->image = (char **)malloc(rows * sizeof(char *))) == 0)
        goto nomem;
    for (cp = p->image; cp < p->image + rows; ++cp)
    {
        if ((*cp = malloc(cols)) == 0)
            goto nomem;
        bclear(*cp, cols);
    }
    if ((p->attr = (char **)malloc(rows * sizeof(char *))) == 0)
        goto nomem;
    for (cp = p->attr; cp < p->attr + rows; ++cp)
    {
        if ((*cp = malloc(cols)) == 0)
            goto nomem;
        bzero(*cp, cols);
    }
    if ((p->tabs = malloc(cols + 1)) == 0) /* +1 because 0 <= x <= cols */
        goto nomem;
    ResetScreen(p);
    p->active = 0;
    p->ptyfd = f;
    strncpy(p->cmd, Filename(args[0]), MAXSTR - 1);
    p->cmd[MAXSTR - 1] = '\0';

    {
        debug_log("1. Entering fork sequence...");
        switch (p->wpid = fork())
        {
        case -1:
            debug_log("ERR: Fork failed!");
            Msg(errno, "Cannot fork");
            free(p);
            return -1;

        case 0:
            /* --- CHILD PROCESS --- */
            debug_log("CHILD: Process started.");
            mypid = getpid();

            debug_log("CHILD: Attempting to detach from old /dev/tty...");
            if ((f = open("/dev/tty", O_RDWR)) != -1)
            {
                ioctl(f, TIOCNOTTY, (char *)0);
                close(f);
                debug_log("CHILD: Detached from old /dev/tty successfully.");
            }
            else
            {
                debug_log("CHILD: No old /dev/tty to detach from.");
            }

            debug_log("CHILD: About to call open(TtyName)... THIS MIGHT HANG");
            if ((tf = open(TtyName, O_RDWR)) == -1)
            {
                debug_log("CHILD: ERR: Cannot open TtyName!");
                SendErrorMsg("Cannot open %s: %s", TtyName, sys_errlist[errno]);
                exit(1);
            }
            debug_log("CHILD: Successfully opened TtyName!");

            debug_log("CHILD: Executing dup2 loops...");
            dup2(tf, 0);
            dup2(tf, 1);
            dup2(tf, 2);
            for (f = getdtablesize() - 1; f > 2; f--)
                close(f);

            debug_log("CHILD: Setting process groups...");
            ioctl(0, TIOCSPGRP, &mypid);
            setpgrp(0, mypid);
            SetTTY(0, &OldMode);

            debug_log("CHILD: Preparing environment...");
            NewEnv[2] = MakeTermcap(aflag);
            sprintf(ebuf, "WINDOW=%d", n);
            NewEnv[3] = ebuf;

            debug_log("CHILD: About to call execve(). Last stop!");
            execve(prog, args, NewEnv);

            debug_log("CHILD: ERR: execve failed!");
            SendErrorMsg("Cannot exec %s: %s", prog, sys_errlist[errno]);
            sleep(2);
            exit(1);

        default:
            /* --- PARENT PROCESS --- */
            debug_log("PARENT: Fork completed. Passing through default branch.");
            break;
        }

        debug_log("PARENT: Exiting MakeWindow cleanly, returning window ID.");
        return n;
    }
}

static DumpWindow()
{
    register i, j, k;
    register char *p;
    register FILE *f;
    char fn[20];

    sprintf(fn, "hardcopy.%d", CurrNum);
    if ((f = fopen(fn, "w")) == NULL)
    {
        Msg(0, "Cannot open \"%s\".", fn);
        return;
    }
    Msg(0, "Dumping screen image...");
    for (i = 0; i < rows; ++i)
    {
        p = curr->image[i];
        for (k = cols - 1; k >= 0 && p[k] == ' '; --k)
            ;
        for (j = 0; j <= k; ++j)
            putc(p[j], f);
        putc('\n', f);
    }
    fclose(f);
    Msg(0, "Screen image written to \"%s\".", fn);
}

static ShowWindows()
{
    char buf[1024];
    register char *s;
    register struct win **pp, *p;

    for (s = buf, pp = wtab; pp < wtab + MAXWIN; ++pp)
    {
        if ((p = *pp) == 0)
            continue;
        if (s - buf + 5 + strlen(p->cmd) > cols - 1)
            break;
        if (s > buf)
        {
            *s++ = ' ';
            *s++ = ' ';
        }
        *s++ = pp - wtab + '0';
        if (p == curr)
            *s++ = '*';
        *s++ = ' ';
        strcpy(s, p->cmd);
        s += strlen(s);
    }
    Msg(0, buf);
}

static OpenPTY()
{
    register char *p, *l, *d;
    register i, f, tf;

    /* Make sure fcntl.h constants like O_NDELAY are visible here */
#include <fcntl.h>

    strcpy(PtyName, PtyProto);
    strcpy(TtyName, TtyProto);
    for (p = PtyName, i = 0; *p != 'X'; ++p, ++i)
        ;
    for (l = "pqr"; *p = *l; ++l)
    {
        for (d = "0123456789abcdef"; p[1] = *d; ++d)
        {
            if ((f = open(PtyName, O_RDWR)) != -1)
            {
                TtyName[i] = p[0];
                TtyName[i + 1] = p[1];

                /* FIX: Add O_NDELAY to prevent 2.11BSD pt_tty deadlock */
                if ((tf = open(TtyName, O_RDWR | O_NDELAY)) != -1)
                {
                    close(tf);
                    return f;
                }
                close(f);
            }
        }
    }
    return -1;
}

static SetTTY(fd, mp) struct mode *mp;
{
    ioctl(fd, TIOCSETP, &mp->m_ttyb);
    ioctl(fd, TIOCSETC, &mp->m_tchars);
    ioctl(fd, TIOCSLTC, &mp->m_ltchars);
    ioctl(fd, TIOCLSET, &mp->m_lmode);
    ioctl(fd, TIOCSETD, &mp->m_ldisc);
}

static GetTTY(fd, mp) struct mode *mp;
{
    ioctl(fd, TIOCGETP, &mp->m_ttyb);
    ioctl(fd, TIOCGETC, &mp->m_tchars);
    ioctl(fd, TIOCGLTC, &mp->m_ltchars);
    ioctl(fd, TIOCLGET, &mp->m_lmode);
    ioctl(fd, TIOCGETD, &mp->m_ldisc);
}

static SetMode(op, np) struct mode *op, *np;
{
    *np = *op;
    np->m_ttyb.sg_flags &= ~(CRMOD | ECHO);
    np->m_ttyb.sg_flags |= CBREAK;
    np->m_tchars.t_intrc = -1;
    np->m_tchars.t_quitc = -1;
    np->m_ltchars.t_suspc = -1;
    np->m_ltchars.t_dsuspc = -1;
    np->m_ltchars.t_flushc = -1;
    np->m_ltchars.t_lnextc = -1;
}

static DetachTerm()
{
    register i;
    register pid;
    register mypid;
    register f;
    int syncfd[2];
    char syncch;

    if (!Attached)
        return;
    RemoveStatus(curr);
    FinitTerm();
    SetTTY(0, &OldMode);

    if (pipe(syncfd) == -1)
    {
        SetTTY(0, &NewMode);
        Activate(curr);
        Msg(errno, "detach pipe");
        return;
    }

    if ((pid = fork()) == -1)
    {
        close(syncfd[0]);
        close(syncfd[1]);
        SetTTY(0, &NewMode);
        Activate(curr);
        Msg(errno, "detach fork");
        return;
    }
    if (pid > 0)
    {
        close(syncfd[1]);
        (void)read(syncfd[0], &syncch, 1);
        close(syncfd[0]);
        (void)write(1, "[detached]\r\n", 12);
        HasWindow = 0;
        exit(0);
    }

    close(syncfd[0]);
    signal(SIGHUP, SIG_IGN);

    mypid = getpid();
    setpgrp(0, mypid);
    if ((f = open("/dev/tty", O_RDWR)) != -1)
    {
        ioctl(f, TIOCNOTTY, (char *)0);
        close(f);
    }

    syncch = '1';
    (void)write(syncfd[1], &syncch, 1);
    close(syncfd[1]);

    Attached = 0;
    status = 0;
    if (AttachSock != -1)
    {
        close(AttachSock);
        AttachSock = -1;
    }
    for (i = 0; i < MAXWIN; ++i)
        if (wtab[i])
            wtab[i]->active = 0;
    close(0);
    close(1);
    close(2);
    if (open("/dev/null", O_RDWR) == 0)
    {
        dup2(0, 1);
        dup2(0, 2);
    }
}

static SessionAlive(path) char *path;
{
    register s;
    int err;
    int len;
    struct sockaddr_un sun;

    if ((s = socket(AF_UNIX, SOCK_STREAM, 0)) == -1)
        return 0;
    sun.sun_family = AF_UNIX;
    strcpy(sun.sun_path, path);
    len = sizeof(struct sockaddr_un);
    if (connect(s, (struct sockaddr *)&sun, len) == -1)
    {
        err = errno;
        close(s);
        if (err == ECONNREFUSED || err == ENOENT)
            return 0;
        /* Unknown connect errors are treated as alive to avoid deleting live sessions. */
        return 1;
    }
    close(s);
    return 1;
}

static EnsureSockDir()
{
    struct stat s;

    if ((home = getenv("HOME")) == 0)
        Msg(0, "$HOME is undefined.");
    sprintf(SockPath, "%s/%s", home, SockDir);
    if (stat(SockPath, &s) == -1)
    {
        if (errno == ENOENT)
        {
            if (mkdir(SockPath, 0700) == -1)
                Msg(errno, "Cannot make directory %s", SockPath);
        }
        else
            Msg(errno, "Cannot get status of %s", SockPath);
    }
    else
    {
        if ((s.st_mode & S_IFMT) != S_IFDIR)
            Msg(0, "%s is not a directory.", SockPath);
        if ((s.st_mode & 0777) != 0700)
            Msg(0, "Directory %s must have mode 700.", SockPath);
    }
}

static CheckSockName(client)
{
    register char *p;

    if (client)
    {
        if ((SockName = getenv("STY")) == 0 || *SockName == '\0')
            Msg(0, "$STY is undefined or invalid.");
    }
    else
    {
        if ((p = ttyname(0)) == 0 || (p = ttyname(1)) == 0 ||
            (p = ttyname(2)) == 0 || *p == '\0')
            Msg(0, "screen must run on a tty.");
        SockName = Filename(p);
    }
    EnsureSockDir();
    strcat(SockPath, "/");
    strcat(SockPath, SockName);
}

static FindOnlySession(namebuf, buflen) char *namebuf;
{
    int count = 0;
    DIR *dp;
    struct direct *de;
    char path[512];

    if ((dp = opendir(SockPath)) == 0)
        return 0;
    while ((de = readdir(dp)) != 0)
    {
        if (de->d_ino == 0)
            continue;
        if (de->d_name[0] == '.' && (de->d_name[1] == '\0' ||
                                     (de->d_name[1] == '.' && de->d_name[2] == '\0')))
            continue;
        sprintf(path, "%s/%s", SockPath, de->d_name);
        if (!SessionAlive(path))
        {
            (void)unlink(path);
            continue;
        }
        strncpy(namebuf, de->d_name, buflen - 1);
        namebuf[buflen - 1] = '\0';
        ++count;
    }
    closedir(dp);
    return count;
}

static ListSessions()
{
    int count = 0;
    char path[512];

    EnsureSockDir();
    printf("There are sessions on:\n");
    {
        DIR *dp;
        struct direct *de;

        if ((dp = opendir(SockPath)) == 0)
        {
            printf("\tNo Sockets found.\n");
            return;
        }
        while ((de = readdir(dp)) != 0)
        {
            if (de->d_ino == 0)
                continue;
            if (de->d_name[0] == '.' && (de->d_name[1] == '\0' ||
                                         (de->d_name[1] == '.' && de->d_name[2] == '\0')))
                continue;
            sprintf(path, "%s/%s", SockPath, de->d_name);
            if (!SessionAlive(path))
            {
                (void)unlink(path);
                continue;
            }
            printf("\t%s\n", de->d_name);
            ++count;
        }
        closedir(dp);
    }

    if (count == 0)
        printf("\tNo Sockets found.\n");
}

static WipeSessions()
{
    int count = 0;
    DIR *dp;
    struct direct *de;
    char path[512];

    EnsureSockDir();
    if ((dp = opendir(SockPath)) == 0)
    {
        printf("No sockets found.\n");
        return;
    }
    while ((de = readdir(dp)) != 0)
    {
        if (de->d_ino == 0)
            continue;
        if (de->d_name[0] == '.' && (de->d_name[1] == '\0' ||
                                     (de->d_name[1] == '.' && de->d_name[2] == '\0')))
            continue;
        sprintf(path, "%s/%s", SockPath, de->d_name);
        if (SessionAlive(path))
            continue;
        if (unlink(path) == 0)
        {
            printf("Removed stale session %s\n", de->d_name);
            ++count;
        }
    }
    closedir(dp);
    if (count == 0)
        printf("No stale sockets found.\n");
}

static CheckSockNameForAttach(name) char *name;
{
    static char only[64];
    register char *p;

    EnsureSockDir();
    if (name && *name)
        SockName = name;
    else if ((p = getenv("STY")) != 0 && *p != '\0')
        SockName = p;
    else if (FindOnlySession(only, sizeof(only)) == 1)
        SockName = only;
    else
        Msg(0, "Specify session name: screen -r [session]");

    strcat(SockPath, "/");
    strcat(SockPath, SockName);
}

static MakeServerSocket()
{
    register s;
    struct sockaddr_un sun;
    int len; /* Add a temporary variable for the length */

    (void)unlink(SockPath);
    if ((s = socket(AF_UNIX, SOCK_STREAM, 0)) == -1)
        Msg(errno, "socket");
    sun.sun_family = AF_UNIX;
    strcpy(sun.sun_path, SockPath);

    /* Assign the size here to keep the compiler happy */
    len = sizeof(struct sockaddr_un);

    if (bind(s, (struct sockaddr *)&sun, len) == -1)
        Msg(errno, "bind");
    if (listen(s, 5) == -1)
        Msg(errno, "listen");
    return s;
}

static MakeClientSocket()
{
    register s;
    int len;
    struct sockaddr_un sun;

    if ((s = socket(AF_UNIX, SOCK_STREAM, 0)) == -1)
        Msg(errno, "socket");
    sun.sun_family = AF_UNIX;
    strcpy(sun.sun_path, SockPath);
    len = sizeof(struct sockaddr_un);
    if (connect(s, (struct sockaddr *)&sun, len) == -1)
        Msg(errno, "connect: %s", SockPath);
    return s;
}

static SendCreateMsg(s, ac, av, aflag) char **av;
{
    struct msg m;
    register char *p;
    register len, n;

    m.type = MSG_CREATE;
    for (p = m.m.create.line, n = 0; --ac && n < MAXARGS - 1; ++n)
    {
        len = strlen(*++av) + 1;
        if (p + len >= m.m.create.line + MAXLINE)
            break;
        strcpy(p, *av);
        p += len;
    }
    m.m.create.nargs = n;
    m.m.create.aflag = aflag;
    if (write(s, &m, sizeof(m)) != sizeof(m))
        Msg(errno, "write");
}

static SendAttachMsg(s, tty) char *tty;
{
    struct msg m;

    m.type = MSG_ATTACH;
    strncpy(m.m.message, tty, MAXLINE - 1);
    m.m.message[MAXLINE - 1] = '\0';
    if (write(s, &m, sizeof(m)) != sizeof(m))
        Msg(errno, "write");
}

/*VARARGS1*/
static SendErrorMsg(fmt, p1, p2, p3, p4, p5, p6) char *fmt;
{
    register s;
    struct msg m;

    s = MakeClientSocket();
    m.type = MSG_ERROR;
    sprintf(m.m.message, fmt, p1, p2, p3, p4, p5, p6);
    (void)write(s, &m, sizeof(m));
    close(s);
}

static ReceiveMsg(s)
{
    register ns;
    struct sockaddr_un sun;
    int len = sizeof(sun);
    struct msg m;

    if ((ns = accept(s, (struct sockaddr *)&sun, &len)) == -1)
    {
        if (errno == EINTR || errno == EWOULDBLOCK || errno == 38)
            return;
        Msg(errno, "accept");
        return;
    }
    if ((len = read(ns, &m, sizeof(m))) != sizeof(m))
    {
        if (len == -1)
            Msg(errno, "read");
        else if (len == 0)
        {
            close(ns);
            return;
        }
        else
            Msg(0, "Short message (%d bytes)", len);
        close(ns);
        return;
    }
    switch (m.type)
    {
    case MSG_CREATE:
        ExecCreate(&m);
        break;
    case MSG_ATTACH:
        ExecAttach(ns, &m);
        break;
    case MSG_ERROR:
        Msg(0, "%s", m.m.message);
        break;
    default:
        Msg(0, "Invalid message (type %d).", m.type);
    }
    if (ns != AttachSock)
        close(ns);
}

static ExecAttach(ns, mp) struct msg *mp;
{
    struct msg rm;
    int tf;
    int mypid;

    if (Attached)
    {
        rm.type = MSG_ERROR;
        strcpy(rm.m.message, "Session is already attached.");
        (void)write(ns, &rm, sizeof(rm));
        return;
    }
    if ((tf = open(mp->m.message, O_RDWR)) == -1)
    {
        rm.type = MSG_ERROR;
        sprintf(rm.m.message, "Cannot open %s: %s", mp->m.message, sys_errlist[errno]);
        (void)write(ns, &rm, sizeof(rm));
        return;
    }
    dup2(tf, 0);
    dup2(tf, 1);
    dup2(tf, 2);
    if (tf > 2)
        close(tf);

    mypid = getpid();
    ioctl(0, TIOCSPGRP, &mypid);
    setpgrp(0, mypid);

    GetTTY(0, &OldMode);
    SetMode(&OldMode, &NewMode);
    SetTTY(0, &NewMode);
    SetCurrWindow(CurrNum);
    Activate(curr);
    inlen = 0;
    ESCseen = 0;
    Attached = 1;
    AttachSock = ns;

    rm.type = MSG_ATTACH_OK;
    rm.m.message[0] = '\0';
    (void)write(ns, &rm, sizeof(rm));
}

static ExecCreate(mp) struct msg *mp;
{
    char *args[MAXARGS];
    register n;
    register char **pp = args, *p = mp->m.create.line;

    for (n = mp->m.create.nargs; n > 0; --n)
    {
        *pp++ = p;
        p += strlen(p) + 1;
    }
    *pp = 0;
    if ((n = MakeWindow(mp->m.create.line, args, mp->m.create.aflag, 0)) != -1)
        SwitchWindow(n);
}

static ReadRc(fn) char *fn;
{
    FILE *f;
    register char *p, **pp, **ap;
    register argc, num, c;
    char buf[256];
    char *args[MAXARGS];
    int key;

    ap = args;
    if ((f = fopen(fn, "r")) == NULL)
        return;
    while (fgets(buf, 256, f) != NULL)
    {
        if (p = rindex(buf, '\n'))
            *p = '\0';
        if ((argc = Parse(fn, buf, ap)) == 0)
            continue;
        if (strcmp(ap[0], "escape") == 0)
        {
            p = ap[1];
            if (argc < 2 || strlen(p) != 2)
                Msg(0, "%s: two characters required after escape.", fn);
            Esc = *p++;
            MetaEsc = *p;
        }
        else if (strcmp(ap[0], "screen") == 0)
        {
            num = 0;
            if (argc > 1 && IsNum(ap[1], 10))
            {
                num = atoi(ap[1]);
                if (num < 0 || num > MAXWIN - 1)
                    Msg(0, "%s: illegal screen number %d.", fn, num);
                --argc;
                ++ap;
            }
            if (argc < 2)
            {
                ap[1] = ShellProg;
                argc = 2;
            }
            ap[argc] = 0;
            (void)MakeWindow(ap[1], ap + 1, 0, num);
        }
        else if (strcmp(ap[0], "bind") == 0)
        {
            p = ap[1];
            if (argc < 2 || *p == '\0')
                Msg(0, "%s: key expected after bind.", fn);
            if (p[1] == '\0')
            {
                key = *p;
            }
            else if (p[0] == '^' && p[1] != '\0' && p[2] == '\0')
            {
                c = p[1];
                if (isupper(c))
                    p[1] = tolower(c);
                key = Ctrl(c);
            }
            else if (IsNum(p, 7))
            {
                (void)sscanf(p, "%o", &key);
            }
            else
            {
                Msg(0,
                    "%s: bind: character, ^x, or octal number expected.", fn);
            }
            if (argc < 3)
            {
                ktab[key].type = 0;
            }
            else
            {
                for (pp = KeyNames; *pp; ++pp)
                    if (strcmp(ap[2], *pp) == 0)
                        break;
                if (*pp)
                {
                    ktab[key].type = pp - KeyNames + 1;
                }
                else if (ap[2][0] == '/')
                {
                    ktab[key].type = KEY_CREATE;
                    ktab[key].args = SaveArgs(argc - 2, ap + 2);
                }
                else
                    Msg(0, "%s: unknown function \"%s\".", fn, ap[2]);
            }
        }
        else
            Msg(0, "%s: unknown keyword \"%s\".", fn, ap[0]);
    }
    fclose(f);
}

static Parse(fn, buf, args) char *fn, *buf, **args;
{
    register char *p = buf, **ap = args;
    register delim, argc = 0;

    argc = 0;
    for (;;)
    {
        while (*p && (*p == ' ' || *p == '\t'))
            ++p;
        if (*p == '\0' || *p == '#')
            return argc;
        if (argc > MAXARGS - 1)
            Msg(0, "%s: too many tokens.", fn);
        delim = 0;
        if (*p == '"' || *p == '\'')
        {
            delim = *p;
            *p = '\0';
            ++p;
        }
        ++argc;
        *ap = p;
        ++ap;
        while (*p && !(delim ? *p == delim : (*p == ' ' || *p == '\t')))
            ++p;
        if (*p == '\0')
        {
            if (delim)
                Msg(0, "%s: Missing quote.", fn);
            else
                return argc;
        }
        *p++ = '\0';
    }
}

static char **SaveArgs(argc, argv)
register argc;
register char **argv;
{
    register char **ap, **pp;

    if ((pp = ap = (char **)malloc((argc + 1) * sizeof(char **))) == 0)
        Msg(0, "Out of memory.");
    while (argc--)
    {
        if ((*pp = malloc(strlen(*argv) + 1)) == 0)
            Msg(0, "Out of memory.");
        strcpy(*pp, *argv);
        ++pp;
        ++argv;
    }
    *pp = 0;
    return ap;
}

static MakeNewEnv()
{
    register char **op, **np = NewEnv;
    static char buf[MAXSTR];

    if (strlen(SockName) > MAXSTR - 5)
        SockName = "?";
    sprintf(buf, "STY=%s", SockName);
    *np++ = buf;
    *np++ = Term;
    np += 2;
    for (op = environ; *op; ++op)
    {
        if (np == NewEnv + MAXARGS - 1)
            break;
        if (!IsSymbol(*op, "TERM") && !IsSymbol(*op, "TERMCAP") && !IsSymbol(*op, "STY"))
            *np++ = *op;
    }
    *np = 0;
}

static IsSymbol(e, s) register char *e, *s;
{
    register char *p;
    register n;

    for (p = e; *p && *p != '='; ++p)
        ;
    if (*p)
    {
        *p = '\0';
        n = strcmp(e, s);
        *p = '=';
        return n == 0;
    }
    return 0;
}

/*VARARGS2*/
Msg(err, fmt, p1, p2, p3, p4, p5, p6) char *fmt;
{
    char buf[1024];
    register char *p = buf;

    sprintf(p, fmt, p1, p2, p3, p4, p5, p6);
    if (err)
    {
        p += strlen(p);
        if (err > 0 && err < sys_nerr)
            sprintf(p, ": %s", sys_errlist[err]);
        else
            sprintf(p, ": Error %d", err);
    }
    if (HasWindow)
    {
        if (Attached)
            MakeStatus(buf, curr);
        else
            debug_log(buf);
    }
    else
    {
        printf("%s\r\n", buf);
        exit(1);
    }
}

bclear(p, n) char *p;
{
    bcopy(blank, p, n);
}

static char *Filename(s)
char *s;
{
    register char *p;

    p = s + strlen(s) - 1;
    while (p >= s && *p != '/')
        --p;
    return ++p;
}

static IsNum(s, base) register char *s;
register base;
{
    for (base += '0'; *s; ++s)
        if (*s < '0' || *s > base)
            return 0;
    return 1;
}
