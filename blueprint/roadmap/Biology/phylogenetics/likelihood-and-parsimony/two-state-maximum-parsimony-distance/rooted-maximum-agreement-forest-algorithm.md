# Rooted maximum agreement forest algorithm

This page concerns the exponential running time needed to compute a rooted maximum agreement forest of two rooted binary phylogenetic trees on the same n taxa.

**Setting.** Let $T, T'$ be rooted binary phylogenetic trees on a taxon set $X$ with $|X| = n$. A *character* is a partition of $X$ into states; it is *convex* on $T$ if the minimal subtrees spanning its states are vertex-disjoint. For $Y \subseteq X$, $T[Y]$ is the minimal subtree of $T$ spanning $Y$, and $T|Y$ is $T[Y]$ with its degree-2 vertices suppressed, read as a rooted tree. A *rooted agreement forest* of $T, T'$ is a partition $\{X_1, \ldots, X_k\}$ of $X$ such that $T|X_i = T'|X_i$ as rooted trees for each $i$, and the subtrees $T[X_i]$ are pairwise vertex-disjoint in $T$ and the subtrees $T'[X_i]$ pairwise vertex-disjoint in $T'$; a *rooted maximum agreement forest* is one with the fewest components. *Fixed-parameter branching* is a branching algorithm deciding, in time exponential in $k$ rather than $n$, whether a rooted agreement forest with at most $k$ components exists. $O^*(\cdot)$ is $O(\cdot)$ with polynomial factors in $n$ suppressed.

**Theorem.** The enumeration of characters convex on $T$, combined with fixed-parameter branching, computes a maximum agreement forest of $T, T'$, and a rooted one in $O^*(2.0649^n)$ time, that is, a rooted maximum agreement forest of $T, T'$ in $O^*(2.0649^n)$ time.

## Sources

- Steven Kelk, Ruben Meuwese and Stephan Wagner, "Convex Characters, Algorithms, and Matchings", SIAM Journal on Discrete Mathematics 38 (2024), 380–411, <https://doi.org/10.1137/21m1463999>; numbering as in arXiv:2111.12632: Theorem 3.
