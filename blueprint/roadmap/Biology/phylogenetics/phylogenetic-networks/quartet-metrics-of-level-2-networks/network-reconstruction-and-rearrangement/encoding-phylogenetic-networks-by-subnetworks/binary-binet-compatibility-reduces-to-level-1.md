# Binary binet compatibility reduces to level 1

This page considers a thin collection of binary level-1 binets. It asks whether allowing an arbitrary binary network, instead of a binary level-1 network, changes which such collections can be displayed.

**Setting.** A **binet** is a rooted phylogenetic network with exactly two leaves. A phylogenetic network is **binary** if the root and every tree vertex have out-degree 2 and every reticulation vertex (a vertex of in-degree greater than 1) has in-degree 2 and out-degree 1. A binary network is **level-1** if each of its biconnected components contains at most one reticulation vertex. On $\{x,y\}$ there are exactly three binary level-1 binets: the tree $T(x,y)$, and the two reticulate binets $R(x;y)$ and $R(y;x)$. A network $N$ on $X$ **displays** the binet $N|_{\{x,y\}}$ obtained by restricting to the two leaves. $\mathfrak B(N)$ is the set of all binets it displays, and $N$ displays a collection $\mathfrak B$ of binets if $\mathfrak B \subseteq \mathfrak B(N)$. A collection $\mathfrak B$ of binary level-1 binets is **on $X$** if the union of the leaf sets of its binets is $X$. It is **thin** if it has at most one binet per pair.

**Theorem.** Let $\mathfrak B$ be a thin collection of binary level-1 binets on $X$. Then $\mathfrak B$ is displayed by some binary network if and only if it is displayed by a binary level-1 network.

## Sources

- Leo van Iersel, Vincent Moulton, Eveline de Swart and Taoyang Wu, "Binets: fundamental building blocks for phylogenetic networks", arXiv:1701.08995 (2017), section "Displaying binets by binary networks", Theorem thm:binary, <https://doi.org/10.48550/arXiv.1701.08995>. Published version: Bulletin of Mathematical Biology 79 (2017) 1135–1154, <https://doi.org/10.1007/s11538-017-0275-4>.
