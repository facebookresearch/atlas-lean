# One-third bound for maximum binet compatibility

This page considers a set of binary level-1 binets that may not all be displayed by one network. It asks what fraction of them a single binary level-1 network can always display.

**Setting.** A **binet** is a rooted phylogenetic network with exactly two leaves. A phylogenetic network is **binary** if the root and every tree vertex have out-degree 2 and every reticulation vertex (a vertex of in-degree greater than 1) has in-degree 2 and out-degree 1. A binary network is **level-1** if each of its biconnected components contains at most one reticulation vertex. On $\{x,y\}$ there are exactly three binary level-1 binets: the tree $T(x,y)$, and the two reticulate binets $R(x;y)$ and $R(y;x)$. In $R(x;y)$ the leaf $y$ lies below the reticulation of the single cycle and $x$ does not. A network $N$ on $X$ **displays** the binet $N|_{\{x,y\}}$ obtained by restricting to the two leaves, and $\mathfrak B(N)$ is the set of all binets it displays. A set of binets is **on $X$** if the union of the leaf sets of its binets is $X$. For a set $\mathfrak B$ of binets, $|\mathfrak B|$ is the number of binets in it. A network $N$ displays a binet of $\mathfrak B$ if that binet lies in $\mathfrak B(N)$.

**Theorem.** Let $\mathfrak B$ be a set of binary level-1 binets on $X$. Then some binary level-1 network always displays at least $|\mathfrak B|/3$ of the binets.

## Expansion

The one-third bound is a counting argument. Either a third of the binets are tree type and any binary tree works. Otherwise, after fixing a leaf order $x_1,\ldots,x_n$, the larger of the two classes $\{R(x_i;x_j): i<j\}$ and $\{R(x_j;x_i): i<j\}$ has at least $|\mathfrak B|/3$ members of $\mathfrak B$. That class is displayed by a single comb-shaped level-1 network.

## Sources

- Leo van Iersel, Vincent Moulton, Eveline de Swart and Taoyang Wu, "Binets: fundamental building blocks for phylogenetic networks", arXiv:1701.08995 (2017), section "Maximum Binet Compatibility", Theorem thm:questionmark, <https://doi.org/10.48550/arXiv.1701.08995>. Published version: Bulletin of Mathematical Biology 79 (2017) 1135–1154, <https://doi.org/10.1007/s11538-017-0275-4>.
