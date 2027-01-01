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
- [Colored incidence graphs for query occurrences](incidence-graphs-for-query-occurrences.md)
- [Removing vertex colors with pendant vertices](removing-colors-from-query-incidence-graphs.md)
- [Boolean queries for undirected graphs](boolean-queries-for-undirected-graphs.md)

## Expansion

Check the encoding assumptions against Corollary 5.3, p. 65. For the forward reduction compose the incidence graph construction with the removal of colors. In the reverse reduction use Boolean queries over the same unary and binary relations for both graphs. Extend both transformations to malformed encodings by returning a fixed negative instance.

## Sources

- S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Corollary 5.3, p. 65 (not read; unverified).
