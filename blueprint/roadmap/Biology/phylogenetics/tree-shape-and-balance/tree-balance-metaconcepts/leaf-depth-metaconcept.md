# Leaf depth metaconcept

**Setting.** A *rooted tree* has exactly one vertex of in-degree $0$, the root, a unique path from the root to every vertex, and no vertex of out-degree $1$; $\mathcal{T}^\ast_n$ ($n\ge1$) is the set of isomorphism classes of rooted trees with $n$ leaves and $\mathcal{BT}^\ast_n\subseteq\mathcal{T}^\ast_n$ the binary ones, in which every inner vertex has two children. For $n=1$ the tree is a single vertex, at once root and leaf, with no inner vertex. The depth $\delta_T(x)$ of a leaf $x$ is the number of edges on the path from the root to $x$; it is $0$ only for the one-vertex tree and at least $1$ otherwise.

**Definition.** The *leaf depth sequence* $\Delta(T)$ is the list of the depths of the $n$ leaves of $T$ in ascending order. For a function $f:\mathbb{R}_{\ge0}\to\mathbb{R}$, the (first-order) **leaf depth metaconcept** is the real-valued tree shape statistic on $\mathcal{T}^\ast_n$ (and, by restriction, on $\mathcal{BT}^\ast_n$)

$$\Phi^{\Delta}_f(T)=\sum_{x\ \text{leaf}} f\big(\delta_T(x)\big)=\sum_{i=1}^{n} f\big(\Delta(T)_i\big).$$

For $n=1$, $\Phi^{\Delta}_f(T)=f(0)$.

## Expansion

Unlike the clade size sequence, $\Delta(T)$ always has $n$ entries. With $f(\delta)=\delta$ the metaconcept is the Sackin index $S(T)=\sum_x\delta_T(x)$, see [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-and-colless-building-blocks/sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md). In the source the function of a metaconcept is defined on $\mathbb{R}_{\ge c}$, where $c$ is the smallest first entry of the sorted sequence over the trees considered. Section 2.1 (p. 8) notes that for $n\ge2$ the minimal leaf depth is $1$, so $c=1$. The hypotheses on $f$ in the leaf depth results are therefore conditions on $\mathbb{R}_{\ge1}$. For $n=1$ the single tree is one vertex of depth $0$ (pp. 3–4), so $c=0$ and the value is $f(0)$, as in the source's Proposition 3.36. This is why $f$ is defined here on $\mathbb{R}_{\ge0}$. The values can be negative, so the results state the extremal conditions directly.

## Remarks

**The source's claims beyond the statement above.**

> Moreover, two leaves $x,y\in V_{L}(T)$ are said to form a *cherry*, if they have the same parent, which is then also called a *cherry parent*.
>
> Given a tree $T$ and a vertex $v\in V(T)$, we denote by $T_{v}$ the *pending subtree* of $T$ rooted in $v$ and use $n_{T}(v)$ (or $n_{v}$ for brevity) to denote the number of leaves in $T_{v}$, also called the *clade size* of $v$.
>
> Now let $T$ be a rooted binary tree and let $v\in\mathring{V}(T)$ be an inner vertex of $T$ with children $v_{1}$ and $v_{2}$. The *balance value* $b_{T}(v)$ (or $b_{v}$ for brevity) of $v$ is defined as $b_{T}(v):=|n_{v_{1}}-n_{v_{2}}|$. An inner vertex $v$ is called *balanced* if it fulfills $b_{T}(v)\leq 1$ and *perfectly balanced* if $b_{T}(v)=0$.
>
> First, the *maximally balanced tree* (or mb-tree for brevity), denoted by $T^{mb}_{n}$, is the rooted binary tree with $n$ leaves in which all inner vertices are balanced. Recursively, a rooted binary tree with $n\geq 2$ leaves is maximally balanced if its root is balanced and its two maximal pending subtrees are maximally balanced.
>
> Second, the *greedy from the bottom tree* (or gfb-tree for brevity), denoted by $T^{gfb}_{n}$, is the rooted binary tree with $n$ leaves that results from greedily clustering trees of minimal leaf numbers, starting with $n$ single vertices and proceeding until only one tree is left as described by [7, Algorithm 2].
>
> Third, the *fully balanced tree of height $h$* (or fb-tree for brevity), denoted by $T^{fb}_{h}$ is the rooted binary tree with $n=2^{h}$ leaves with $h\in\mathbb{N}_{\geq 0}$, in which all leaves have depth precisely $h$.
>
> Fourth, the *caterpillar tree* (or simply *caterpillar*), denoted by $T^{cat}_{n}$, is the rooted binary tree with $n$ leaves that fulfills either $n=1$, or $n\geq 2$ and additionally has exactly one cherry.
>
> Finally, the *star tree*, denoted by $T^{star}_{n}$, is the rooted tree with $n$ leaves that either satisfies $n=1$, or $n\geq 2$ and additionally has a single inner vertex (the root), which is adjacent to all leaves.
>
> Notice that all trees introduced above are unique (up to isomorphism) and have the property that all their pending subtrees are (smaller) trees of the same type.

— M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", arXiv:2506.08614v3, Section 2.1, "Ancestors, descendants, and (attaching) cherries", "(Maximal) pending subtrees, clade sizes, and standard decomposition", "Balance values, (perfectly) balanced vertices, and cophenetic values" and "Important (families of) trees".

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Section 2.1: rooted trees, depth and cherries (pp. 3–4), the maximally balanced tree (p. 4), the greedy-from-the-bottom tree, fully balanced tree, caterpillar and star (p. 5), the leaf depth sequence (pp. 7–8), the metaconcept of order one, with $f$ defined on $\mathbb{R}_{\ge c}$ and $c=1$ for $n\ge2$ (p. 8); the one-vertex case in Proposition 3.36 (p. 45) and Table 1 (Sackin index, p. 10).
