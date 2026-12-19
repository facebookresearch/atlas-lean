# Every total while query is a fixpoint query if and only if PTIME equals PSPACE

Every total while query is a fixpoint query if and only if $\mathrm{PTIME} = \mathrm{PSPACE}$.

## Depends on

- [Partial and inflationary fixpoint logic](partial-and-inflationary-fixpoint-logic.md)
- [While programs with destructive and cumulative assignment](while-programs.md)
- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/pspace.md)

## Proof depends on

- [Fixpoint expresses the total qptime queries and while the total qpspace queries on ordered databases](fixpoint-and-while-on-ordered-databases.md)

## Expansion

- The "only if" part follows from the characterization on ordered databases.
- The "if" part uses a normal form for while queries, applied to a total while query: each while query is the composition of a fixpoint query that computes and orders the blocks of a congruence partition of the tuples, followed by a while query whose computation is isomorphic to one on an ordered database. The source describes this normal form only informally and credits it to Abiteboul and Vianu.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 17.4.3 and its crux, p. 453, with the normal form for while described on pp. 452–453. The source states the theorem for all while queries; its crux applies Theorem 17.4.2(a) to the second, ordered part of a while query in normal form (p. 453), so with the total form of Theorem 17.4.2 it proves the form for total while queries stated here.
