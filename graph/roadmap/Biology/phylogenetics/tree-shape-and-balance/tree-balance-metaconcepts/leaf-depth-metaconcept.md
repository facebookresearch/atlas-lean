# Leaf depth metaconcept

**Setting.** A *rooted tree* has exactly one vertex of in-degree $0$, the root, a unique path from the root to every vertex, and no vertex of out-degree $1$. The leaves of a rooted tree are its vertices with no child, and the depth $\delta_T(x)$ of a leaf $x$ is the number of edges on the path from the root to $x$.

**Definition.** For a finite rooted tree $T$ and a function $f:\mathbb{R}_{\ge0}\to\mathbb{R}$, the (first-order) **leaf depth metaconcept** is

$$\Phi^{\Delta}_f(T)=\sum_{x\ \text{leaf}} f\big(\delta_T(x)\big),$$

the sum over all leaves of $T$, each depth, a natural number, taken as a nonnegative real. The function $f$ is arbitrary; its values may be negative.

## Remarks

**The source's claims beyond the statement above.**

> If $n=1$, $T$ consists of only one vertex, which is at the same time the root and its only leaf.

— M. Fischer, T. N. Hamann and K. Wicke, arXiv:2506.08614v3, Section 2.1, "Rooted trees".

> the leaf depth sequence of a tree $T\in\mathcal{T}^{\ast}_{n}$ is the list of leaf depths of all its leaves, arranged in ascending order. We denote this sequence by $\Delta(T):=(\delta_{1},\ldots,\delta_{n})$, where $\Delta(T)_{i}$ represents the $i$-th entry of $\Delta(T)$. Unlike the clade size sequence, the leaf depth sequence has always length $n$, regardless of whether the tree is binary.

— ibid., Section 2.1, "Balance value sequence, clade size sequence, and leaf depth sequence".

> the *leaf depth metaconcept* (LDM) *of order $\omega$* defined as
>
> $$\Phi^{\Delta}_{f}(T):=\sum\limits_{\delta\in\Delta(T)}f(\delta,o_{1}(T),\ldots,o_{\omega-1}(T)).$$
>
> Note that for $n\geq 2$ the minimal balance value is $0$, the minimal clade size is $2$, and the minimal leaf depth is $1$. Hence, the value $c$ in the definition of the metaconcept equals the respective value.

— ibid., Section 2.1, "Balance value metaconcept, clade size metaconcept, and leaf depth metaconcept".

> Let $f$ be an arbitrary function, and let $f_{m}$ be an affine function with slope $m\in\mathbb{R}$ and intercept $a=0$. If $n=1$, we have $\Phi^{\mathcal{B}}_{f}\left(T^{b}\right)=0$, $\Phi^{\mathcal{N}}_{f}(T)=0$, $\Phi^{\Delta}_{f_{m}}(T)=f_{m}(0)=0$.

— ibid., Section 3.2.4, "Locality and recursiveness", the argument following Proposition 3.36.

> Moreover, two leaves $x,y\in V_{L}(T)$ are said to form a *cherry*, if they have the same parent, which is then also called a *cherry parent*.
>
> […]
>
> Given a tree $T$ and a vertex $v\in V(T)$, we denote by $T_{v}$ the *pending subtree* of $T$ rooted in $v$ and use $n_{T}(v)$ (or $n_{v}$ for brevity) to denote the number of leaves in $T_{v}$, also called the *clade size* of $v$.
>
> […]
>
> Now let $T$ be a rooted binary tree and let $v\in\mathring{V}(T)$ be an inner vertex of $T$ with children $v_{1}$ and $v_{2}$. The *balance value* $b_{T}(v)$ (or $b_{v}$ for brevity) of $v$ is defined as $b_{T}(v):=|n_{v_{1}}-n_{v_{2}}|$. An inner vertex $v$ is called *balanced* if it fulfills $b_{T}(v)\leq 1$ and *perfectly balanced* if $b_{T}(v)=0$.
>
> […]
>
> First, the *maximally balanced tree* (or mb-tree for brevity), denoted by $T^{mb}_{n}$, is the rooted binary tree with $n$ leaves in which all inner vertices are balanced. Recursively, a rooted binary tree with $n\geq 2$ leaves is maximally balanced if its root is balanced and its two maximal pending subtrees are maximally balanced.
>
> Second, the *greedy from the bottom tree* (or gfb-tree for brevity), denoted by $T^{gfb}_{n}$, is the rooted binary tree with $n$ leaves that results from greedily clustering trees of minimal leaf numbers, starting with $n$ single vertices and proceeding until only one tree is left as described by [7, Algorithm 2].
>
> Third, the *fully balanced tree of height $h$* (or fb-tree for brevity), denoted by $T^{fb}_{h}$ is the rooted binary tree with $n=2^{h}$ leaves with $h\in\mathbb{N}_{\geq 0}$, in which all leaves have depth precisely $h$.
>
> […]
>
> Fourth, the *caterpillar tree* (or simply *caterpillar*), denoted by $T^{cat}_{n}$, is the rooted binary tree with $n$ leaves that fulfills either $n=1$, or $n\geq 2$ and additionally has exactly one cherry.
>
> Finally, the *star tree*, denoted by $T^{star}_{n}$, is the rooted tree with $n$ leaves that either satisfies $n=1$, or $n\geq 2$ and additionally has a single inner vertex (the root), which is adjacent to all leaves.
>
> Notice that all trees introduced above are unique (up to isomorphism) and have the property that all their pending subtrees are (smaller) trees of the same type.

— M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", arXiv:2506.08614v3, Section 2.1, "Ancestors, descendants, and (attaching) cherries", "(Maximal) pending subtrees, clade sizes, and standard decomposition", "Balance values, (perfectly) balanced vertices, and cophenetic values" and "Important (families of) trees".

## Related topics

- [Leaf Depth Sequence](leaf-depth-sequence.md)

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Section 2.1: rooted trees, depth and cherries (pp. 3–4), the maximally balanced tree (p. 4), the greedy-from-the-bottom tree, fully balanced tree, caterpillar and star (p. 5), the leaf depth sequence (pp. 7–8), the metaconcept of order one, with $f$ defined on $\mathbb{R}_{\ge c}$ and $c=1$ for $n\ge2$ (p. 8); the one-vertex case in Proposition 3.36 (p. 45).
