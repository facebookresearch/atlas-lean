# Fixpoint expresses QPTIME and while expresses QPSPACE on ordered databases

1. On ordered databases, the fixpoint queries are exactly the queries in $\mathrm{qptime}$.
2. On ordered databases, the while queries are exactly the queries in $\mathrm{qpspace}$.

## Depends on

- [The fixpoint queries: inflationary while, fixpoint logic and Datalog with negation are equivalent](fixpoint-queries.md)
- [The while queries: while, partial fixpoint logic and noninflationary Datalog are equivalent](while-queries.md)
- [Queries and query complexity classes](queries-and-query-complexity-classes.md)
- [Ordered databases](ordered-databases.md)

## Expansion

- The inclusions of the fixpoint queries in $\mathrm{qptime}$ and of the while queries in $\mathrm{qpspace}$ are Exercise 17.11 (p. 460).
- For the converse of part 1, a $\mathrm{CALC}{+}\mu^+$ query simulates a polynomial-time Turing machine in three phases: encode the ordered input, simulate the machine, and decode its output. Tape cells and timestamps are $k$-tuples of constants, ordered lexicographically through a definable successor relation on $k$-tuples, and all configurations are kept in a single relation since an inflationary computation never deletes. Part 2 is similar, without the restriction to inflationary computation.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 17.4.2 and its proof, pp. 447–451.
