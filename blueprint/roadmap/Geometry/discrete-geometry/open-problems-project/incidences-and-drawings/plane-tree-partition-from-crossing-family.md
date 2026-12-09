# A crossing family saves classes in a plane-tree partition

Let $P$ be $n\ge 2$ planar points in general position. If their complete geometric graph contains $p\ge 1$ pairwise properly crossing edges, then its edges can be partitioned into at most $n-p$ plane trees. A plane tree here is a connected acyclic plane subgraph, not necessarily spanning. In particular, $n-p$ is an upper bound on the number of crossing-free colors needed on this point set.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](proper-crossing-conflict-graph.md), including crossing families and the interpretation of color classes.
- Trees, the open unbounded regions of a line arrangement, and double stars (trees formed by joining the centers of two stars).

## Proof depends on

The crossing family is used to construct the partition; the fact that its edges need different colors only gives a lower bound, not this upper bound.

## Expansion

- Isolate the line-arrangement construction in Bose, Hurtado, Rivera-Campo, and Wood's Lemma 14. The supporting lines can be adjusted so that each open unbounded region contains an endpoint of a segment in the crossing family.
- Use their Theorems 9 and 13 to partition the complete graph on one representative per region into plane double stars. Then partition the remaining incident edges into stars centered at the remaining points. The count is $p+(n-2p)=n-p$.

## Sources

- P. Bose, F. Hurtado, E. Rivera-Campo, and D. R. Wood, [*Partitions of complete geometric graphs into plane trees*](https://doi.org/10.1016/j.comgeo.2005.08.006), *Computational Geometry* 34 (2006), 116–125; [author copy](https://dccg.upc.edu/people/ferran/GeometricTreePartitionRevisedFinal.pdf), Theorems 9 and 13 and Lemma 14.
- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, Lemma 5, the partition implication.
