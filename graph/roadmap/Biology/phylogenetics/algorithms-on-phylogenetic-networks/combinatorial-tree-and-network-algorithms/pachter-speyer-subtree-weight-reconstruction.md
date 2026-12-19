# Pachter-Speyer reconstruction of trees from subtree weights

A weighted phylogenetic tree is determined by the total weights of the subtrees spanned by all m-element sets of leaves, provided the number of leaves is at least 2m − 1, generalizing reconstruction from pairwise distances.

Let $\mathcal W_X$ be the class of phylogenetic $X$-trees with no vertices of degree two and strictly positive edge weights, $n=\lvert X\rvert$, and let $m\ge2$. The $m$-dissimilarity map $D_m(T)$ assigns to each $m$-subset $S\subseteq X$ the total weight of the smallest subtree of $T$ containing $S$.

**Theorem (Pachter–Speyer, 2004).** Under the hypotheses above, if $n\ge2m-1$ then $D_m$ determines $T$ together with its edge weights:

$$
n\ge2m-1,\ T,T'\in\mathcal W_X\ \text{and}\ D_m(T)=D_m(T')\ \implies\ T\cong T'\ \text{by a weight-preserving isomorphism fixing }X .
$$

For $m=2$ this is the classical fact that a tree metric determines its weighted tree. The proof recovers the induced quartet topologies and the split weights from sums of $m$-subtree weights.

## Depends on

None.

## Proof depends on

- [An unrooted binary tree is determined by its quartets](../../splits-and-quartets/splits-compatibility-ultrametrics-and-upgma/iso-of-displays-quartet-iff.md)
- [Split decomposition of a tree metric and uniqueness of lengths](../../distance-methods/neighbor-joining/split-decomposition-of-a-tree-metric-and-uniquen.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. m-dissimilarity maps from subtree weights.
2. Recovery of pairwise distances or splits from m-subtree weights.
3. Proof of uniqueness for n >= 2m-1 and sharpness.

## Sources

- [L. Pachter and D. Speyer, *Reconstructing trees from subtree weights*, Applied Mathematics Letters (2004)](https://doi.org/10.1016/s0893-9659(04)90095-x)
