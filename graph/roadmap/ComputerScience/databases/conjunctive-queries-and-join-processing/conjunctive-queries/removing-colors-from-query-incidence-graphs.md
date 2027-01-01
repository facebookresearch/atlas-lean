# Removing vertex colors with pendant vertices

Given two finite simple undirected graphs with vertex colors given by finite binary strings, number the $k$ colors occurring in their union from $0$ to $k-1$ using the same numbering for both graphs. At each original vertex of color $j$, attach $j+2$ new vertices, each adjacent only to that vertex. Forget the colors.

The resulting graphs are isomorphic if and only if the original graphs admit an isomorphism preserving each color. In fact every isomorphism of the resulting graphs restricts to such an isomorphism, and every color-preserving isomorphism extends. If there are $N$ original vertices in total, at most $N(k+1)$ new vertices and as many new edges are needed. This is a polynomial-time transformation of explicit vertex, color and edge lists.

## Depends on

- [Simple graphs](../../../../GraphTheory/graphs-subgraphs-homomorphisms/simple-graphs-and-adjacency/an-irreflexive-symmetric-relation.md)
- [Computing within a bound](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/polynomial-time-on-single-tape-machines/computes-within.md)

## Proof depends on

None.

## Expansion

Recover the original vertices by degree, then recover the colors by counting neighbors of degree one. Include originally isolated vertices.

## Sources

Derived here. For the equivalence of the decision problems, see S. Chaudhuri and M. Y. Vardi, *Optimization of Real Conjunctive Queries*, PODS 1993, §5, Corollary 5.3, p. 65.
