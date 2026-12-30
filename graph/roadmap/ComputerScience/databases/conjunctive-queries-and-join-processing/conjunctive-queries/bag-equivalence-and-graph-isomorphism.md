# Bag equivalence and graph isomorphism are polynomial-time equivalent

Consider these two decision problems:

- Given two conjunctive queries without constants and without inequalities, in which every head variable occurs in the body, over a common schema and with equal output arity, decide whether they are bag-equivalent.
- Given two finite simple undirected graphs, decide whether a bijection of their vertex sets preserves and reflects adjacency.

Each problem has a polynomial-time many-one reduction to the other. Queries are given explicitly, listing the head and every body occurrence with its arguments. Graphs are given by explicit vertex and edge lists, including isolated vertices in the vertex list. Names and indices can be written as delimited binary strings.

## Depends on

- [Bag equivalence of conjunctive queries](bag-equivalence-of-conjunctive-queries.md)
- [Simple graphs](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [Polynomial-time many-one reducibility](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/polytime-many-one.md)

## Proof depends on

- [Bag equivalence is query isomorphism](bag-equivalence-iff-query-isomorphism.md)

## Expansion

A good expansion starts by checking the statement against Corollary 5.3 of the source cited below, p. 65. It then separates the two reductions. In the encoding as a graph, distinguish relation symbols, argument and head positions, variables and individual atom occurrences, and remove colors without losing isomorphism. In the reverse encoding, preserve isolated vertices and make the two orientations of an undirected edge interchangeable.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Corollary 5.3, p. 65 (not read; unverified).
