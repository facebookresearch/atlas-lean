# Colored incidence graphs for query occurrences

Consider two conjunctive queries without constants or inequalities over a common schema, with equal head arity and every head variable in the body. Represent each query by the following finite simple undirected graph. All four kinds of vertices have disjoint sets of colors.

- One vertex for each body variable, all of the same color.
- One vertex for each body occurrence, colored by its relation symbol.
- For each argument of each occurrence, a new vertex colored by the argument position. Join it to the occurrence and to the variable occupying that position.
- For each head position, a new vertex colored by that position. Join it to its variable.

There are no other edges. Colors are shared between the two graphs and must be preserved exactly. The queries are isomorphic with their bodies counted as multisets if and only if their graphs admit a color-preserving isomorphism. The construction takes polynomial time on explicit lists of heads, body occurrences and arguments with delimited binary names.

## Depends on

- [Isomorphism of conjunctive queries with repeated atoms](isomorphism-of-conjunctive-queries-with-repetitions.md)
- [Simple graphs](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [Computing within a bound](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/computes-within.md)

## Proof depends on

None.

## Expansion

Check the correspondence for repeated arguments, repeated head variables and separate occurrences of a nullary relation.

## Sources

Derived here. For the equivalence of the decision problems, see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Corollary 5.3, p. 65.
