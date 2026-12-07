# Subtree reduction preserves hybridization number

This page concerns two rooted binary phylogenetic trees that share a pendant subtree. It asks how the hybridization number of the two trees changes when that shared subtree is collapsed to one leaf in both trees.

**Definitions.** A rooted binary phylogenetic $X$-tree has leaf set $X$, a root of degree two and all other internal vertices of degree three. A hybridization network $\mathcal H$ on $X$ is a rooted acyclic digraph with leaf set $X$. Its vertices of in-degree at least two are hybridization vertices, and its hybridization number $h(\mathcal H)$ is the number of hybridization vertices. A network displays a tree if the tree can be obtained from the network by deleting a subset of its edges, together with any resulting isolated vertices, and suppressing any degree-two vertex. For two rooted binary $X$-trees $S, T$, $h(S,T)$ is the minimum of $h(\mathcal H)$ over networks displaying both. A pendant subtree of a tree is a vertex together with all its descendants. It occurs identically in $S$ and $T$ if it has the same leaf set and the same topology in both trees, and it is maximal if no larger pendant subtree occurs identically in both. Let $S', T'$ be the trees obtained from $S, T$ by the replacement below.

**Lemma.** *Subtree reduction.* Replace a maximal pendant subtree with at least two leaves that occurs identically in $S$ and $T$ by a single new leaf; then $h(S,T) = h(S',T')$.

## Depends on

None.

## Proof depends on

- [Cluster reduction adds hybridization numbers](cluster-reduction-adds-hybridization-numbers.md)

## Expansion

A common pendant subtree never needs to be cut.

## Sources

- M. Bordewich, S. Linz, K. St John, C. Semple, "A reduction algorithm for computing the hybridization number of two trees", Evolutionary Bioinformatics Online 3:86–98 (2007), Section 2.1 (Subtree reduction), PMCID PMC2684132.
