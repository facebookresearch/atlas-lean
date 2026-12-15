# Leaf depth metaconcept

**Setting.** A *rooted tree* has exactly one vertex of in-degree $0$, the root, a unique path from the root to every vertex, and no vertex of out-degree $1$. The leaves of a rooted tree are its vertices with no child, and the depth $\delta_T(x)$ of a leaf $x$ is the number of edges on the path from the root to $x$.

**Definition.** For a finite rooted tree $T$ and a function $f:\mathbb{R}_{\ge0}\to\mathbb{R}$, the (first-order) **leaf depth metaconcept** is

$$\Phi^{\Delta}_f(T)=\sum_{x\ \text{leaf}} f\big(\delta_T(x)\big),$$

the sum over all leaves of $T$, each depth, a natural number, taken as a nonnegative real. The function $f$ is arbitrary; its values may be negative.

## Remarks

**The source's claims beyond the statement above.**

For $n=1$, $T$ is a single vertex, which serves both as its root and as its sole leaf.

— M. Fischer, T. N. Hamann and K. Wicke, arXiv:2506.08614v3, Section 2.1, "Rooted trees".

The leaf depth sequence $\Delta(T):=(\delta_{1},\ldots,\delta_{n})$ of a tree $T\in\mathcal{T}^{\ast}_{n}$ lists the depths of all of its leaves in nondecreasing order, $\Delta(T)_{i}$ being its $i$-th entry; in contrast to the clade size sequence, it always has $n$ entries, whether or not the tree is binary.

— ibid., Section 2.1, "Balance value sequence, clade size sequence, and leaf depth sequence".

The *leaf depth metaconcept* (LDM) *of order $\omega$* is

$$\Phi^{\Delta}_{f}(T):=\sum\limits_{\delta\in\Delta(T)}f(\delta,o_{1}(T),\ldots,o_{\omega-1}(T)).$$

For $n\geq 2$, the smallest balance value is $0$, the smallest clade size $2$ and the smallest leaf depth $1$, so that the value $c$ in the metaconcept's definition is the corresponding one of these.

— ibid., Section 2.1, "Balance value metaconcept, clade size metaconcept, and leaf depth metaconcept".

For any function $f$ and an affine function $f_{m}$ of slope $m\in\mathbb{R}$ and intercept $a=0$, the case $n=1$ gives $\Phi^{\mathcal{B}}_{f}\left(T^{b}\right)=0$, $\Phi^{\mathcal{N}}_{f}(T)=0$, $\Phi^{\Delta}_{f_{m}}(T)=f_{m}(0)=0$.

— ibid., Section 3.2.4, "Locality and recursiveness", the argument following Proposition 3.36.

Two leaves $x,y\in V_{L}(T)$ with a common parent form a *cherry*, and that parent is called a *cherry parent*.

For a tree $T$ and a vertex $v\in V(T)$, $T_{v}$ is the *pending subtree* of $T$ rooted at $v$, and the *clade size* of $v$ is its number of leaves, $n_{T}(v)$ (or $n_{v}$ for short).

For a rooted binary tree $T$ and an inner vertex $v\in\mathring{V}(T)$ with children $v_{1}$ and $v_{2}$, the *balance value* of $v$ is $b_{T}(v):=|n_{v_{1}}-n_{v_{2}}|$ (or $b_{v}$ for short), and an inner vertex $v$ is *balanced* when $b_{T}(v)\leq 1$ and *perfectly balanced* when $b_{T}(v)=0$.

The *maximally balanced tree* $T^{mb}_{n}$ (or mb-tree for short) is the rooted binary tree on $n$ leaves all of whose inner vertices are balanced; in recursive terms, a rooted binary tree with $n\geq 2$ leaves is maximally balanced when both of its maximal pending subtrees are maximally balanced and the root itself is balanced.

The *greedy from the bottom tree* $T^{gfb}_{n}$ (or gfb-tree for short) is the rooted binary tree on $n$ leaves built by greedy clustering of the trees with the fewest leaves, from $n$ single vertices until a single tree remains, as in [7, Algorithm 2].

The *fully balanced tree of height $h$*, $T^{fb}_{h}$ (or fb-tree for short), is the rooted binary tree on $n=2^{h}$ leaves, $h\in\mathbb{N}_{\geq 0}$, all of whose leaves have depth exactly $h$.

The *caterpillar tree* $T^{cat}_{n}$ (or just *caterpillar*) is the rooted binary tree on $n$ leaves for which $n=1$, or $n\geq 2$ and there is exactly one cherry.

The *star tree* $T^{star}_{n}$ is the rooted tree on $n$ leaves for which $n=1$, or $n\geq 2$ and the root is its only inner vertex, adjacent to every leaf.

Each of these trees is unique (up to isomorphism), and its pending subtrees are smaller trees of the same kind.

— M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance", arXiv:2506.08614v3, Section 2.1, "Ancestors, descendants, and (attaching) cherries", "(Maximal) pending subtrees, clade sizes, and standard decomposition", "Balance values, (perfectly) balanced vertices, and cophenetic values" and "Important (families of) trees".

## Related topics

- [Leaf Depth Sequence](leaf-depth-sequence.md)

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Section 2.1: rooted trees, depth and cherries (pp. 3–4), the maximally balanced tree (p. 4), the greedy-from-the-bottom tree, fully balanced tree, caterpillar and star (p. 5), the leaf depth sequence (pp. 7–8), the metaconcept of order one, with $f$ defined on $\mathbb{R}_{\ge c}$ and $c=1$ for $n\ge2$ (p. 8); the one-vertex case in Proposition 3.36 (p. 45).
