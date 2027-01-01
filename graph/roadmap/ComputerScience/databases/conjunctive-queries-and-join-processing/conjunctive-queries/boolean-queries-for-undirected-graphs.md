# Boolean queries for undirected graphs

Fix a unary relation $U$ and a binary relation $E$. From a finite simple undirected graph $G$ form a query with empty head, a distinct variable $x_v$ for every vertex $v$, and the following body:

- one occurrence of $U(x_v)$ for each vertex $v$;
- one occurrence each of $E(x_v,x_w)$ and $E(x_w,x_v)$ for every unordered edge $\{v,w\}$.

Two such graphs are isomorphic if and only if the corresponding queries are isomorphic. With explicit vertex and edge lists this construction takes polynomial time. A graph with no vertices gives the empty body.

## Depends on

- [Simple graphs](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [Isomorphism of conjunctive queries with repeated atoms](isomorphism-of-conjunctive-queries-with-repetitions.md)
- [Computing within a bound](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/computes-within.md)

## Proof depends on

None.

## Expansion

Recover the vertex map from the variable map. Check that each isolated vertex contributes a variable and that neither ordering of an edge is preferred.

## Sources

Derived here. For the equivalence of the decision problems, see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Corollary 5.3, p. 65.
