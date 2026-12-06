# Leaf depth metaconcept

**Setting.** A *rooted tree* has exactly one vertex of in-degree $0$, the root, a unique path from the root to every vertex, and no vertex of out-degree $1$; $\mathcal{T}^\ast_n$ ($n\ge1$) is the set of isomorphism classes of rooted trees with $n$ leaves and $\mathcal{BT}^\ast_n\subseteq\mathcal{T}^\ast_n$ the binary ones, in which every inner vertex has two children. For $n=1$ the tree is a single vertex, at once root and leaf, with no inner vertex. The depth $\delta_T(x)$ of a leaf $x$ is the number of edges on the path from the root to $x$; it is $0$ only for the one-vertex tree and at least $1$ otherwise.

**Named trees.** Two leaves form a *cherry* if they have the same parent. The *caterpillar* $T^{cat}_n$ is the binary tree with $n$ leaves that is the one-vertex tree if $n=1$ and has exactly one cherry if $n\ge2$. For $h\ge0$, the *fully balanced tree* $T^{fb}_h$ is the binary tree with $2^h$ leaves, all of depth $h$ (the one-vertex tree for $h=0$). The *star* $T^{star}_n$ is the one-vertex tree if $n=1$, and otherwise the tree whose root is its only inner vertex, adjacent to all $n$ leaves. Each of these trees is unique up to isomorphism.

**Definition.** The *leaf depth sequence* $\Delta(T)$ is the list of the depths of the $n$ leaves of $T$ in ascending order. For a function $f:\mathbb{R}_{\ge0}\to\mathbb{R}$, the (first-order) **leaf depth metaconcept** is the real-valued tree shape statistic on $\mathcal{T}^\ast_n$ (and, by restriction, on $\mathcal{BT}^\ast_n$)

$$\Phi^{\Delta}_f(T)=\sum_{x\ \text{leaf}} f\big(\delta_T(x)\big)=\sum_{i=1}^{n} f\big(\Delta(T)_i\big).$$

For $n=1$, $\Phi^{\Delta}_f(T)=f(0)$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Unlike the clade size sequence, $\Delta(T)$ always has $n$ entries. With $f(\delta)=\delta$ the metaconcept is the Sackin index $S(T)=\sum_x\delta_T(x)$, see [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-and-colless-building-blocks/sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md). For $n\ge2$ only depths at least $1$ occur, so the results in this folder assume properties of $f$ on $\mathbb{R}_{\ge1}$; for $n=1$ there is a single tree. The values can be negative, so the results state the extremal conditions directly.

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Section 2.1: rooted trees, depth and cherries (pp. 3–4), the fully balanced tree, caterpillar and star (p. 5), the leaf depth sequence (pp. 7–8), the metaconcept of order one (p. 8) and Table 1 (Sackin index, p. 10).
