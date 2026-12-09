# Local Max-Cut under the flip neighbourhood is PLS-complete

The local search problem Local Max-Cut asks, given an undirected graph with integer edge weights, for a cut $(S, V \setminus S)$ such that moving any single vertex to the other side does not increase the total weight of cut edges. Local Max-Cut is PLS-complete.

## Proof sketch

Reduce from a PLS-complete circuit local search problem (Flip for Boolean circuits) through a chain of tight reductions via weighted satisfiability problems with the flip neighbourhood, ending at positive not-all-equal satisfiability with weighted clauses; with two-literal clauses this is exactly Local Max-Cut, the clause $x \ne y$ of weight $w$ being an edge of weight $w$ between the vertices of $x$ and $y$.

## Depends on

- [PLS reduction and tight PLS reduction](pls-reduction-and-tight-reduction.md)
- [MAX-CUT as an optimization problem](../../../../TheoryOfComputation/pcp-and-inapproximability/inapproximability-of-max-cut/max-cut.md)
- [The class PLS](../../../../TheoryOfComputation/complexity-classes/total-search-problems/the-class-pls.md)
- [PLS is contained in TFNP](../../../../TheoryOfComputation/complexity-classes/total-search-problems/pls-is-contained-in-tfnp.md)
- [PLS-reductions between local search problems](../../../../TheoryOfComputation/complexity-classes/total-search-problems/pls-reductions-between-local-search-problems.md)

## Sources

- A. A. Schäffer, M. Yannakakis, "Simple Local Search Problems that are Hard to Solve", SIAM Journal on Computing 20(1) (1991).
- D. S. Johnson, C. H. Papadimitriou, M. Yannakakis, "How easy is local search?", Journal of Computer and System Sciences 37(1) (1988).
- T. Roughgarden, *Stanford CS364A Algorithmic Game Theory*, Lecture 19, 2013, Fact 2.2, <https://theory.stanford.edu/~tim/f13/l/l19.pdf>
