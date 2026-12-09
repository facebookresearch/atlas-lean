# Stable triplet covers are shellable lassos

This page asks whether the distances on the cords of a stable triplet cover of a fully resolved tree can be extended, one quartet at a time, to all leaf pairs. It also asks what that says about recovering the tree and its edge weights.

Let $T$ be a fully resolved (all interior vertices of degree $3$) $X$-tree, that is, a tree with leaf set $X$ and no vertex of degree $2$, with $n = |X| \ge 3$ leaves. Let $d_{(T,w)}$ be the path metric on $X$ for a proper (positive) edge weighting $w$. A **cord** is a pair $ab$ of distinct leaves. For a set $\mathcal L$ of cords, $(T,w)$ and $(T',w')$ are $\mathcal L$-isometric if their distances agree on every cord of $\mathcal L$, where $T'$ is any $X$-tree and $w'$ is a proper edge weighting of it. Then $\mathcal L$ is an *edge-weight lasso* for $T$ if $\mathcal L$-isometry of $(T,w)$ and $(T,w')$ forces $w = w'$. It is a *topological lasso* if $\mathcal L$-isometry of $(T,w)$ and $(T',w')$ forces $T' \cong T$, meaning that some bijection between their vertex sets is the identity on $X$ and extends to a graph isomorphism. It is a **strong lasso** if it is both.

Write $\binom X2$ for the set of all cords of $X$. For $Y\subseteq X$, $T|Y$ is the tree obtained by restricting $T$ to $Y$ and suppressing vertices of degree $2$. For four leaves, $ax||yb$ denotes the quartet tree on $\{a,b,x,y\}$ in which the path from $a$ to $x$ and the path from $y$ to $b$ share no vertex. A set $\mathcal L$ of cords with $X=\bigcup\mathcal L$ is a **shellable lasso** for $T$ if the cords of $\binom X2-\mathcal L$ can be ordered $a_1b_1,\dots,a_mb_m$ with the following property. For each $\mu$ there must be two distinct leaves $x_\mu,y_\mu\in X-\{a_\mu,b_\mu\}$ (pivots) such that $T|\{a_\mu,b_\mu,x_\mu,y_\mu\}$ is the quartet tree $a_\mu x_\mu||y_\mu b_\mu$. In addition, every cord among $a_\mu,b_\mu,x_\mu,y_\mu$ other than $a_\mu b_\mu$ must lie in $\mathcal L$ or among $a_1b_1,\dots,a_{\mu-1}b_{\mu-1}$.

Let $\mathrm{clus}(T)$ be the set of clusters (leaf sets on either side of an edge). A map $f:\mathrm{clus}(T)\to X$ is a **stable transversal** if $f(A)\in A$ for all $A$ and $f(A)\in B\subseteq A$ implies $f(B) = f(A)$. For an interior vertex $v$ with component leaf sets $A^1_v, A^2_v, A^3_v$ (the leaf sets of the three components of $T - v$), put

$$\mathcal L_{(T,f)} = \bigcup_{v\ \text{interior}}\big\{f(A^1_v)f(A^2_v),\ f(A^2_v)f(A^3_v),\ f(A^3_v)f(A^1_v)\big\},$$

a **stable triplet cover**.

**Theorem.** If $\mathcal L$ is a stable triplet cover of a fully resolved $X$-tree $T$ with $n \ge 3$, then $\mathcal L$ is a shellable lasso for $T$, hence a strong lasso.

## Expansion

Induct on $n$ by removing a cherry (two leaves adjacent to the same interior vertex). If $y$ is a leaf of a cherry $\{x,y\}$ not chosen by $f$ on the larger clusters, then deleting $y$ gives a fully resolved tree $T'$. The restriction of $f$ is a stable transversal for $\mathrm{clus}(T')$ whose stable triplet cover is $\mathcal L$ minus the two cords at $y$. The two cords at $y$, together with the known distances in $T'$, provide a pair of pivots for each missing cord through $y$. Those pivots form a quartet whose other five distances are already known. This gives a shellable ordering, and shellable lassos are strong lassos.

## Sources

- Katharina T. Huber, Mike Steel, "Reconstructing fully-resolved trees from triplet cover distances", arXiv (2012). Theorem 4.1(ii), Section 4. <https://doi.org/10.48550/arXiv.1209.2391>. Published version: "Tree Reconstruction from Triplet Cover Distances", The Electronic Journal of Combinatorics 21(2) (2014), P2.15, <https://doi.org/10.37236/3388>; locators above refer to the arXiv version.
