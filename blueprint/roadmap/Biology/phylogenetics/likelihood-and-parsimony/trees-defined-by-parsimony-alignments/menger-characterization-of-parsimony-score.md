# Menger characterization of parsimony score

This page describes the parsimony score of a two-state character on a binary phylogenetic tree. It does so in terms of paths in the tree that join leaves in different states.

**Setting.** Let $T$ be a binary phylogenetic $X$-tree. That is, $T$ is a connected acyclic graph whose leaves are bijectively labeled by $X$ and whose inner vertices all have degree 3. A binary character is a map $f: X \to \{a, b\}$. An extension $g$ of $f$ assigns states to all vertices of $T$ and agrees with $f$ on $X$. Its changing number $ch(g)$ is the number of edges whose endpoints get different states. The parsimony score is $l(f, T) = \min_g ch(g)$, the minimum over all extensions $g$ of $f$. A leaf-to-leaf path is the unique path in $T$ between two leaves. Paths are edge-disjoint when no two of them share an edge.

**Proposition.** For binary $f$, $l(f, T)$ equals the maximum number of edge-disjoint leaf-to-leaf paths in $T$, each joining a leaf in state $a$ to a leaf in state $b$.

## Proof sketch

The Menger statement is max-flow/min-cut on the tree with the two leaf classes as source and sink.

## Sources

- Mareike Fischer, "Defining Binary Phylogenetic Trees Using Parsimony", *Annals of Combinatorics* 27 (2023), 457–467, <https://doi.org/10.1007/s00026-022-00627-x>. Preprint version: arXiv:2111.04385 (2021), Section 2.2, Proposition 1 (adapted from Semple and Steel, *Phylogenetics*, Lemma 5.1.7 and Corollary 5.1.8), <https://doi.org/10.48550/arXiv.2111.04385>.
