# While equals fixpoint if and only if PTIME equals PSPACE

The while queries coincide with the fixpoint queries if and only if $\mathrm{PTIME} = \mathrm{PSPACE}$.

## Depends on

- [The fixpoint queries: inflationary while, fixpoint logic and Datalog with negation are equivalent](fixpoint-queries.md)
- [The while queries: while, partial fixpoint logic and noninflationary Datalog are equivalent](while-queries.md)
- [Polynomial time on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/p.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/pspace.md)

## Proof depends on

- [Fixpoint expresses QPTIME and while expresses QPSPACE on ordered databases](fixpoint-and-while-on-ordered-databases.md)

## Expansion

- The "only if" part follows from the characterization on ordered databases.
- The "if" part uses a normal form for while queries: each while query is the composition of a fixpoint query that computes and orders the blocks of a congruence partition of the tuples, followed by a while query whose computation is isomorphic to one on an ordered database. The source describes this normal form only informally and credits it to Abiteboul and Vianu.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 17.4.3 and its crux, p. 453, with the normal form for while described on pp. 452–453.
