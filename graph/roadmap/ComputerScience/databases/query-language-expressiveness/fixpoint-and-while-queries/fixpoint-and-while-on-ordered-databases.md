# Fixpoint expresses the total qptime queries and while the total qpspace queries on ordered databases

1. On ordered databases, the fixpoint queries, which are total, are exactly the total queries in $\mathrm{qptime}$.
2. On ordered databases, the total while queries are exactly the total queries in $\mathrm{qpspace}$.

## Depends on

- [Partial and inflationary fixpoint logic](../partial-and-inflationary-fixpoint-logic.md)
- [While and inflationary while query languages](../while-and-inflationary-while-queries.md)
- [Queries and query complexity classes](queries-and-query-complexity-classes.md)
- [Ordered databases](ordered-databases.md)

## Proof depends on

None.

## Expansion

- The inclusions of the fixpoint queries in $\mathrm{qptime}$ and of the while queries in $\mathrm{qpspace}$ are Exercise 17.11 (p. 460).
- For the converse of part 1, a $\mathrm{CALC}{+}\mu^+$ query simulates a polynomial-time Turing machine in three phases: encode the ordered input, simulate the machine, and decode its output. Tape cells and timestamps are $k$-tuples of constants, ordered lexicographically through a definable successor relation on $k$-tuples, and all configurations are kept in a single relation since an inflationary computation never deletes. Part 2 is similar, without the restriction to inflationary computation.

## Sources

- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995, page numbers of the authors' web edition <http://webdam.inria.fr/Alice/pdfs/all.pdf>, Theorem 17.4.2 and its proof, pp. 447–451. The source states the theorem without totality; its proof, which starts from a Turing machine that on input enc(I) produces enc(q(I)) for every ordered instance I (p. 448), proves the total form stated here.
