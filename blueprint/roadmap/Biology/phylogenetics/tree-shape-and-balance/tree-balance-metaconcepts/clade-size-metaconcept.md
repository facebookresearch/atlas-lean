# Clade size metaconcept

**Setting.** A *rooted tree* has exactly one vertex of in-degree $0$, the root, a unique path from the root to every vertex, and no vertex of out-degree $1$; $\mathcal{T}^\ast_n$ ($n\ge1$) is the set of isomorphism classes of rooted trees with $n$ leaves and $\mathcal{BT}^\ast_n\subseteq\mathcal{T}^\ast_n$ the binary ones, in which every inner vertex has two children. For $n=1$ the tree is a single vertex, at once root and leaf, with no inner vertex. For a vertex $v$ of $T$ let $n_v$, its *clade size*, be the number of leaves below $v$; every inner vertex of a tree with $n\ge2$ leaves has clade size at least $2$. The depth of a vertex is the number of edges on the path from the root to it.

**Named trees.** Two leaves form a *cherry* if they have the same parent. The *caterpillar* $T^{cat}_n$ is the binary tree with $n$ leaves that is the one-vertex tree if $n=1$ and has exactly one cherry if $n\ge2$. For $h\ge0$, the *fully balanced tree* $T^{fb}_h$ is the binary tree with $2^h$ leaves, all of depth $h$ (the one-vertex tree for $h=0$). The *maximally balanced tree* $T^{mb}_n$ is the binary tree with $n$ leaves in which the two children of every inner vertex have clade sizes differing by at most $1$. The *greedy-from-the-bottom tree* $T^{gfb}_n$ is the binary tree obtained from $n$ one-vertex trees by repeatedly joining two trees with the fewest leaves until one tree is left. The *star* $T^{star}_n$ is the one-vertex tree if $n=1$, and otherwise the tree whose root is its only inner vertex, adjacent to all $n$ leaves. Each of these trees is unique up to isomorphism.

**Definition.** The *clade size sequence* $\mathcal{N}(T)$ is the list of the clade sizes of the inner vertices of $T$ in ascending order. For a function $f:\mathbb{R}_{\ge2}\to\mathbb{R}$, the (first-order) **clade size metaconcept** is the real-valued tree shape statistic on $\mathcal{T}^\ast_n$ (and, by restriction, on $\mathcal{BT}^\ast_n$)

$$\Phi^{\mathcal{N}}_f(T)=\sum_{v\ \text{inner}} f(n_v)=\sum_{i} f\big(\mathcal{N}(T)_i\big).$$

For $n=1$ the sum is empty and $\Phi^{\mathcal{N}}_f(T)=0$. The function $f$ is **2-positive** if $f(x)>0$ for all $x\ge2$. Properties of $f$ such as being increasing, convex or concave are understood on $\mathbb{R}_{\ge2}$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The sequence $\mathcal{N}(T)$ has $n-1$ entries exactly when $T$ is binary and a single entry exactly when $T$ is a star with $n\ge2$. With $f(x)=x$ the metaconcept is the Sackin index $S(T)=\sum_{v\ \text{inner}} n_v$, which equals the sum of the leaf depths, see [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-and-colless-building-blocks/sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md). The values can be negative (for instance when $f\equiv-1$); the extremal results in this folder therefore state the caterpillar and fully balanced conditions directly. The extremal results are on separate pages: [caterpillar maximization](csm-caterpillar-maximizes.md), [maximum value](csm-maximum-value.md), [the affine case](csm-affine-and-sackin.md), [maximally balanced minimization for strictly convex $f$](csm-maximally-balanced-minimizes-strictly-convex.md) and [star minimization](csm-star-minimizes.md). The minimization by the greedy-from-the-bottom tree for strictly increasing, strictly concave $f$ is on [GFB trees minimize concave subtree-size indices](../greedy-from-the-bottom-trees/gfb-trees-minimize-concave-subtree-size-indices.md).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Section 2.1: rooted trees, depth, clade sizes and cherries (pp. 3–4), the maximally balanced tree (p. 4), the greedy-from-the-bottom tree, fully balanced tree, caterpillar and star (p. 5), the clade size sequence (p. 7), the metaconcept of order one with $c=2$ (p. 8), 2-positive functions (p. 9) and Table 1 (Sackin index, p. 10).
