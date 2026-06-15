CFILES= screen.c ansi.c
OFILES= screen.o ansi.o

BINDIR= /usr/local
MANDIR= /usr/man/cat1
WHATIS= /usr/man/whatis

screen: $(OFILES)
	cc $(CFLAGS) -o screen $(OFILES) -ltermcap

screen.o: screen.c screen.h
	cc $(CFLAGS) -c screen.c

ansi.o: ansi.c screen.h
	cc $(CFLAGS) -c ansi.c

clean: FRC
	rm -f screen $(OFILES)

install: screen FRC
	cp screen $(BINDIR)/screen
	chmod 755 $(BINDIR)/screen
	nroff -man screen.1 > $(MANDIR)/screen.0
	chmod 444 $(MANDIR)/screen.0
	sed -n '/^\.TH/s/.*/screen (1) - screen manager with VT100\/ANSI terminal emulation/p' screen.1 >> $(WHATIS)

FRC:
	@: