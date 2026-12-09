# Stable triplet covers have 2n-3 cords

This page counts the cords of a stable triplet cover of a fully resolved tree. It also asks whether such a cover, viewed as a set of leaf pairs whose distances determine the tree, could be made smaller.

Let $T$ be a fully resolved (all interior vertices of degree $3$) $X$-tree, that is, a tree with leaf set $X$ and no vertex of degree $2$, with $n = |X| \ge 3$ leaves. Let $d_{(T,w)}$ be the path metric on $X$ for a proper (positive) edge weighting $w$. A **cord** is a pair $ab$ of distinct leaves. For a set $\mathcal L$ of cords, $|\mathcal L|$ is the number of its cords. Two weighted trees $(T,w)$ and $(T',w')$ are $\mathcal L$-isometric if their distances agree on every cord of $\mathcal L$, where $T'$ is any $X$-tree and $w'$ is a proper edge weighting of it. Then $\mathcal L$ is an *edge-weight lasso* for $T$ if $\mathcal L$-isometry of $(T,w)$ and $(T,w')$ forces $w = w'$. It is a *topological lasso* if $\mathcal L$-isometry of $(T,w)$ and $(T',w')$ forces $T' \cong T$, meaning that some bijection between their vertex sets is the identity on $X$ and extends to a graph isomorphism. It is a **strong lasso** if it is both. A strong lasso is **minimal** if no strict subset of it is a strong lasso for $T$.

Let $\mathrm{clus}(T)$ be the set of clusters (leaf sets on either side of an edge). A map $f:\mathrm{clus}(T)\to X$ is a **stable transversal** if $f(A)\in A$ for all $A$ and $f(A)\in B\subseteq A$ implies $f(B) = f(A)$. For an interior vertex $v$ with component leaf sets $A^1_v, A^2_v, A^3_v$ (the leaf sets of the three components of $T - v$), put

$$\mathcal L_{(T,f)} = \bigcup_{v\ \text{interior}}\big\{f(A^1_v)f(A^2_v),\ f(A^2_v)f(A^3_v),\ f(A^3_v)f(A^1_v)\big\},$$

a **stable triplet cover**.

**Theorem.** If $\mathcal L$ is a stable triplet cover of a fully resolved $X$-tree $T$ with $n \ge 3$, then $|\mathcal L| = 2n - 3$, so $\mathcal L$ is a minimal strong lasso.

## Expansion

Induct on $n$ by removing a cherry (two leaves adjacent to the same interior vertex). If $y$ is a leaf of a cherry $\{x,y\}$ not chosen by $f$ on the larger clusters, then deleting $y$ gives a fully resolved tree $T'$. The restriction of $f$ is a stable transversal for $\mathrm{clus}(T')$ whose stable triplet cover $\mathcal L'$ is $\mathcal L$ minus the two cords at $y$. Stability guarantees that $y$ appears in exactly two cords, which gives the count $|\mathcal L| = |\mathcal L'| + 2$, starting from $3$ cords at $n = 3$. Minimality holds because a strong lasso on $n$ leaves must determine the $2n-3$ edge weights.

## Sources

- Katharina T. Huber, Mike Steel, "Reconstructing fully-resolved trees from triplet cover distances", arXiv (2012). Theorem 4.1(iii), Section 4. <https://doi.org/10.48550/arXiv.1209.2391>. Published version: "Tree Reconstruction from Triplet Cover Distances", The Electronic Journal of Combinatorics 21(2) (2014), P2.15, <https://doi.org/10.37236/3388>; locators above refer to the arXiv version.
