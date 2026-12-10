# Stable triplet covers form 2d-trees

This page concerns the graph on the leaf set of a fully resolved phylogenetic tree whose edges are the cords of a stable triplet cover. It asks what structure that graph has, expressed as an ordering of its vertices.

Let $T$ be a fully resolved (all interior vertices of degree $3$) $X$-tree, that is, a tree with leaf set $X$ and no vertex of degree $2$, with $n = |X| \ge 3$ leaves. A **cord** is a pair $ab$ of distinct leaves. Let $\mathrm{clus}(T)$ be the set of clusters (leaf sets on either side of an edge). A map $f:\mathrm{clus}(T)\to X$ is a **stable transversal** if $f(A)\in A$ for all $A$ and $f(A)\in B\subseteq A$ implies $f(B) = f(A)$. For an interior vertex $v$ with component leaf sets $A^1_v, A^2_v, A^3_v$ (the leaf sets of the three components of $T - v$), put

$$\mathcal L_{(T,f)} = \bigcup_{v\ \text{interior}}\big\{f(A^1_v)f(A^2_v),\ f(A^2_v)f(A^3_v),\ f(A^3_v)f(A^1_v)\big\},$$

a **stable triplet cover**.

The graph $(X,\mathcal L)$ has vertex set $X$ and an edge between leaves $a$ and $b$ exactly when $ab\in\mathcal L$. Two vertices are adjacent when such an edge joins them. A **$2d$-tree** is a graph whose vertices can be ordered so that the first two are adjacent and every later vertex is adjacent to exactly two of the vertices before it. For an ordering of $X$, $x_i$ ($1\le i\le n$) denotes its $i$-th leaf, so $x_1,\dots,x_n$ lists every leaf of $X$ exactly once. In this notation, $x_1x_2$ is the cord joining the first two leaves, and $x_1,\dots,x_{i-1}$ are the leaves that precede $x_i$.

**Theorem.** If $\mathcal L$ is a stable triplet cover of a fully resolved $X$-tree $T$ with $n \ge 3$, then the graph $(X,\mathcal L)$ is a $2d$-tree: its vertices can be ordered $x_1,\dots,x_n$ with $x_1x_2\in\mathcal L$ and each $x_i$, $i \ge 3$, adjacent to exactly two of $x_1,\dots,x_{i-1}$.

## Expansion

Induct on $n$ by removing a cherry (two leaves adjacent to the same interior vertex). If $y$ is a leaf of a cherry $\{x,y\}$ not chosen by $f$ on the larger clusters, then deleting $y$ gives a fully resolved tree $T'$. The restriction of $f$ is a stable transversal for $\mathrm{clus}(T')$ whose stable triplet cover is $\mathcal L$ minus the two cords at $y$. Stability guarantees that $y$ appears in exactly two cords, which gives the $2d$-tree ordering.

## Sources

- Katharina T. Huber, Mike Steel, "Reconstructing fully-resolved trees from triplet cover distances", arXiv (2012). Theorem 4.1(i), Section 4. <https://doi.org/10.48550/arXiv.1209.2391>. Published version: "Tree Reconstruction from Triplet Cover Distances", The Electronic Journal of Combinatorics 21(2) (2014), P2.15, <https://doi.org/10.37236/3388>; locators above refer to the arXiv version.
