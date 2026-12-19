# Semple-Steel compatibility of binary characters with unicyclic networks

Unrooted networks with a single cycle, which model one reticulation event, can be recognized from character data efficiently: whether a set of binary characters is compatible with some unicyclic network can be decided in polynomial time.

A unicyclic network on a leaf set $X$ with $\lvert X\rvert\ge3$ is obtained from an unrooted binary phylogenetic $X$-tree by subdividing two distinct edges with new vertices $u,v$ and adding the edge $uv$, so that the resulting simple graph has exactly one cycle, its leaves are the labelled degree-one vertices and all other vertices have degree three. A binary character on $X$ is compatible with such a network if it extends to all vertices so that each state class induces a connected subgraph.

**Theorem (Semple–Steel, 2006).** Under the hypotheses above, given $m$ binary characters on $n$ leaves, whether some unicyclic network is compatible with all of them can be decided, and such a network constructed, in time polynomial in $n$ and $m$:

$$
\text{compatibility of }m\text{ binary characters with some unicyclic network on }n\text{ leaves is decidable in time }(nm)^{O(1)} .
$$

The splits displayed by a unicyclic network are circular with respect to an ordering determined by its cycle, which links compatibility to circular split systems; the source also enumerates unicyclic networks.

## Depends on

None.

## Proof depends on

- [Combinatorics and geometry of the space of circular split networks](../../splits-and-quartets/tree-spaces-and-split-systems/space-of-circular-split-networks/combinatorics-and-geometry-of-circular-split-network-space.md)
- [Perfect phylogeny and the four-gamete condition](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/exists-perfect-phylogeny-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Unicyclic networks obtained by joining subdivision points of two edges, and the splits they display.
2. Characterization of character sets compatible with a single cycle.
3. Polynomial-time compatibility test and construction.

## Sources

- [C. Semple and M. Steel, *Unicyclic Networks: Compatibility and Enumeration*, IEEE/ACM Transactions on Computational Biology and Bioinformatics (2006)](https://doi.org/10.1109/tcbb.2006.14)
