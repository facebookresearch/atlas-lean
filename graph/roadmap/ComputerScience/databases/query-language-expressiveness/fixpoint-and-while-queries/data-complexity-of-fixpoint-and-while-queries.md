# The fixpoint queries are complete in PTIME and the while queries in PSPACE

1. Every fixpoint query is in $\mathrm{qptime}$, and the fixpoint queries are complete with respect to $\mathrm{PTIME}$.
2. Every while query is in $\mathrm{qpspace}$, and the while queries are complete with respect to $\mathrm{PSPACE}$.

## Depends on

- [Partial and inflationary fixpoint logic](../partial-and-inflationary-fixpoint-logic.md)
- [While and inflationary while query languages](../while-and-inflationary-while-queries.md)
- [Queries and query complexity classes](queries-and-query-complexity-classes.md)

## Proof depends on

- [Fixpoint expresses the total qptime queries and while the total qpspace queries on ordered databases](fixpoint-and-while-on-ordered-databases.md)

## Expansion

- The upper bounds follow from the inflationary nature of the languages defining the fixpoint queries, since the number of tuples built from the constants of an instance is polynomial in its size, and for the while queries inclusion in $\mathrm{qpspace}$ follows similarly (p. 437; Exercise 17.11, p. 460). A good expansion makes this precise for runs that do not terminate, on which a while query is undefined and its recognition problem has no word.
- Completeness follows from the characterization on ordered databases and from the existence of problems complete for $\mathrm{PTIME}$ and for $\mathrm{PSPACE}$.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 17.3.1 and its crux, p. 437.
