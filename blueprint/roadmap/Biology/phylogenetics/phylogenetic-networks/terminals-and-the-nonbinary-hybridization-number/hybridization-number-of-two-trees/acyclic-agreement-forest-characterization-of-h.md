# Acyclic agreement forest characterization of h

This page concerns two rooted binary phylogenetic trees on the same leaf set. It asks how the least number of hybridization vertices of a network that displays both trees relates to forests that are common to the two trees.

**Definitions.** A rooted binary phylogenetic $X$-tree has leaf set $X$, a root of degree two and all other internal vertices of degree three. A hybridization network $\mathcal H$ on $X$ is a rooted acyclic digraph with leaf set $X$. Its vertices of in-degree at least two are hybridization vertices, and its hybridization number $h(\mathcal H)$ is the number of hybridization vertices. A network displays a tree if the tree can be obtained from the network by deleting a subset of its edges, together with any resulting isolated vertices, and suppressing any degree-two vertex. For two rooted binary $X$-trees $S, T$, $h(S,T)$ is the minimum of $h(\mathcal H)$ over networks displaying both. A forest of $S$ is a collection of vertex-disjoint rooted subtrees of $S$ whose leaf sets partition $X$. An **agreement forest** of $S$ and $T$ is a forest of both. It is **acyclic** if the inheritance graph on its components, ordered by ancestry in $S$ and in $T$, has no directed cycle.

**Theorem.** For two rooted binary phylogenetic $X$-trees $S$ and $T$, $h(S,T) = m(S,T) - 1$, where $m(S,T)$ is the minimum number of components of an acyclic agreement forest of $S$ and $T$.

## Depends on

- [Is Rooted Agreement Forest](../../../inference-and-comparison/kernelization-of-maximum-agreement-forests/rooted-spragreement-forest/is-rooted-agreement-forest.md)

## Proof depends on

None.

## Expansion

Deleting the edges entering each hybridization vertex of an optimal network leaves an acyclic agreement forest with one more component than the hybridization number, and conversely an acyclic forest can be wired back into a network without circular inheritance, which gives the characterization.

## Sources

- M. Bordewich, S. Linz, K. St John, C. Semple, "A reduction algorithm for computing the hybridization number of two trees", Evolutionary Bioinformatics Online 3:86–98 (2007), Section 2, PMCID PMC2684132.
