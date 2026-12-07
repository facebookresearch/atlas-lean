# Stairs2 index of a rooted binary tree

This page defines the stairs2 index of a rooted binary tree. At each inner vertex the index compares the leaf numbers of the two subtrees below that vertex, and it then takes the mean of these comparisons over the tree.

A rooted tree has one root, and every vertex is reached from the root by a unique path. A leaf is a vertex with no children, and an inner vertex is a vertex that is not a leaf. A rooted binary tree is a rooted tree in which every inner vertex has exactly two children. The pending subtree rooted at a vertex $v$ consists of $v$ and all vertices below it. A tree with $n=0$ leaves is the empty tree on zero vertices, and a tree with $n=1$ leaf is a single vertex.

**Definition.** For a rooted binary tree $T$ with $n$ leaves, let $\mathring V(T)$ be its set of inner vertices, and for $v\in\mathring V(T)$ let $n_{v_1},n_{v_2}$ be the leaf numbers of the two maximal pending subtrees rooted at the children of $v$. The **stairs2 index** is $\mathrm{st}_2(T)=0$ if $n\in\{0,1\}$ and, for $n\ge2$,

$$\mathrm{st}_2(T)=\frac{1}{n-1}\sum_{v\in\mathring V(T)}\frac{\min\{n_{v_1},n_{v_2}\}}{\max\{n_{v_1},n_{v_2}\}},$$

the mean ratio of smaller to larger subtree size over the $n-1$ inner vertices.

For example, the unique tree shape on $3$ leaves has inner-vertex ratios $1$ and $\tfrac12$, so $\mathrm{st}_2=\tfrac12(1+\tfrac12)=\tfrac34$.

## Sources

- Bryan Currie and Kristina Wicke, "On the maximum value of the stairs2 index", *Advances in Applied Mathematics* 159 (2024), 102732, <https://doi.org/10.1016/j.aam.2024.102732>. Preprint version: arXiv:2401.08838 (2024), Section 3, Definition 1, <https://doi.org/10.48550/arXiv.2401.08838>.
