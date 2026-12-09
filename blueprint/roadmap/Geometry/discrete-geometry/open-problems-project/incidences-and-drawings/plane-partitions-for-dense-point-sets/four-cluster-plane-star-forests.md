# The four-cluster configuration admits a plane star-forest partition

Let $B_1,B_2,B_3,B_4$ be disjoint sets of $m\geq1$ planar points each, with their union in general position. Suppose every choice $b_i\in B_i$ has $b_4$ strictly inside the triangle $b_1b_2b_3$. The complete geometric graph on their union has an edge partition into at most $3m$ plane subgraphs, each a union of at most two vertex-disjoint stars. A star has all its edges incident to a single center.

## Depends on

- [The proper-crossing conflict graph of a complete geometric graph](../proper-crossing-conflict-graph.md), for the noncrossing condition on each part of an edge partition.
- The interior of a triangle and a choice of one site from each of four disjoint sets.

## Proof depends on

- The three paired-star families in Lemma 7 and Figure 1. In the notation $i\to ij$ for a star at a point of $B_i$ with neighbors in $B_i\cup B_j$, the paired families are $(1\to12,3\to34)$, $(2\to23,4\to41)$, and $(1\to13,2\to24)$. Each pairs the $m$ centers in one cluster with the $m$ centers in the other. The two vertex sets of a pair are disjoint.
- The triangle condition keeps the two stars from crossing. For each family let $B_i,B_j$ be its two outer clusters on one side of the pairing and $B_\ell,B_4$ its other two clusters. An edge between $B_i$ and $B_j$ has all of $B_\ell\cup B_4$ on the same side of its supporting line: fix a site in $B_4$, and use that it is inside the triangle with every site of $B_\ell$. For an edge within one outer cluster and a competing edge from $B_\ell$ to $B_4$, the line of the competing edge separates that outer cluster from any fixed site of the remaining outer cluster. The same separating-line argument using a fixed site of $B_4$ and a fixed site of the remaining outer cluster separates two single outer clusters. For an edge internal to $B_4$ and an edge internal to an outer cluster, fix sites in the other two outer clusters; the altitude relative to their line is strictly smaller for every point of $B_4$ than for any point of the first cluster. A parallel line separates them.
- Every edge internal to a cluster or between two clusters belongs to at least one of the three families. Assign each multiply covered edge to one part only. Removing the duplicates cannot add crossings or destroy the property of being a union of at most two stars.

## Sources

- A. Dumitrescu and J. Pach, [*Partitioning Complete Geometric Graphs on Dense Point Sets into Plane Subgraphs*](https://doi.org/10.4230/LIPIcs.GD.2024.9), GD 2024, §2, pp. 9:3–9:4, Lemma 7 (credited there to Pach, Saghafian and Schnider) and Figure 1.
