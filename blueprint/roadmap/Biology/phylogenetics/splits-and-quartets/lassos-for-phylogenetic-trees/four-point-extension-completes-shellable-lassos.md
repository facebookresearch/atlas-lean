# Four-point extension completes shellable lassos

This page concerns reconstructing a fully resolved weighted tree from the distances on only some of its leaf pairs. Missing distances are inferred repeatedly from quartets of leaves, and the page asks when this inference reaches every pair.

Let $T$ be a fully resolved (all interior vertices of degree $3$) $X$-tree, that is, a tree with leaf set $X$ and no vertex of degree $2$, with $n = |X| \ge 3$ leaves. Let $d = d_{(T,w)}$ be the path metric on $X$ for a proper (positive) edge weighting $w$. A **cord** is a pair $ab$ of distinct leaves, and $\binom X2$ is the set of all cords of $X$. For a set $\mathcal L$ of cords, $d|_{\mathcal L}$ is the restriction of $d$ to the cords of $\mathcal L$.

For $Y\subseteq X$, $T|Y$ is the tree obtained by restricting $T$ to $Y$ and suppressing vertices of degree $2$. For four leaves, $ax||yb$ denotes the quartet tree on $\{a,b,x,y\}$ in which the path from $a$ to $x$ and the path from $y$ to $b$ share no vertex. A set $\mathcal L$ of cords with $X=\bigcup\mathcal L$ is a **shellable lasso** for $T$ if the cords of $\binom X2-\mathcal L$ can be ordered $a_1b_1,\dots,a_mb_m$ with the following property. For each $\mu$ there must be two distinct leaves $x_\mu,y_\mu\in X-\{a_\mu,b_\mu\}$ (pivots) such that $T|\{a_\mu,b_\mu,x_\mu,y_\mu\}$ is the quartet tree $a_\mu x_\mu||y_\mu b_\mu$. In addition, every cord among $a_\mu,b_\mu,x_\mu,y_\mu$ other than $a_\mu b_\mu$ must lie in $\mathcal L$ or among $a_1b_1,\dots,a_{\mu-1}b_{\mu-1}$.

The **four-point extension rule** starts from $\mathcal L$, whose cords count as known. Whenever all cords of a quartet $\{x,y,u,z\}$ of distinct leaves but $xz$ are known and $d(x,y) + d(u,z) < d(x,u) + d(y,z)$, the rule sets $d(x,z) = d(x,u) + d(y,z) - d(y,u)$, and $xz$ then counts as known. Here $d(a,b)$ is the given or assigned value on a known cord $ab$. The closure of $\mathcal L$ under this rule is the set of known cords once the rule yields no new cord.

**Theorem.** If $\mathcal L$ contains a shellable lasso for a fully resolved $X$-tree $T$ and $d = d_{(T,w)}$ for a proper edge weighting $w$, the closure of $\mathcal L$ under the four-point extension rule is all of $\binom X2$, so $T$ and $w$ are reconstructed from $d|_{\mathcal L}$ in polynomial time.

## Sources

- Katharina T. Huber, Mike Steel, "Reconstructing fully-resolved trees from triplet cover distances", arXiv (2012). Theorem 5.1, Section 5. <https://doi.org/10.48550/arXiv.1209.2391>. Published version: "Tree Reconstruction from Triplet Cover Distances", The Electronic Journal of Combinatorics 21(2) (2014), P2.15, <https://doi.org/10.37236/3388>; locators above refer to the arXiv version.
