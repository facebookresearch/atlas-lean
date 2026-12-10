# Stairs2 upper bound and balanced maximizers

This page asks how large the stairs2 index of a rooted binary tree can be. It also asks which trees reach that largest value when the leaf number is a power of two.

For a rooted binary tree $T$ with $n$ leaves, let $\mathring V(T)$ be its set of inner vertices, and for $v\in\mathring V(T)$ let $n_{v_1},n_{v_2}$ be the leaf numbers of the two maximal pending subtrees rooted at the children of $v$. For $n\ge2$ the stairs2 index is

$$\mathrm{st}_2(T)=\frac{1}{n-1}\sum_{v\in\mathring V(T)}\frac{\min\{n_{v_1},n_{v_2}\}}{\max\{n_{v_1},n_{v_2}\}},$$

the mean ratio of smaller to larger subtree size over the $n-1$ inner vertices. The depth of a vertex is the number of edges on the path from the root to it. For $h\ge1$, the fully balanced tree $T^{fb}_h$ of height $h$ is the rooted binary tree with $n=2^h$ leaves in which every leaf has depth $h$.

**Proposition (upper bound).** For every rooted binary tree with $n\ge2$ leaves, $\mathrm{st}_2(T)\le1$. When $n=2^h$, equality holds exactly for the fully balanced tree $T^{fb}_h$ of height $h$, in which every leaf has depth $h$.

## Proof sketch

Every ratio is at most $1$, so $\mathrm{st}_2\le1$, with equality iff every inner vertex splits its leaves evenly, which forces $n$ to be a power of two and the tree to be fully balanced.

## Sources

- Bryan Currie and Kristina Wicke, "On the maximum value of the stairs2 index", *Advances in Applied Mathematics* 159 (2024), 102732, <https://doi.org/10.1016/j.aam.2024.102732>. Preprint version: arXiv:2401.08838 (2024), Section 3, Proposition 1, <https://doi.org/10.48550/arXiv.2401.08838>.
