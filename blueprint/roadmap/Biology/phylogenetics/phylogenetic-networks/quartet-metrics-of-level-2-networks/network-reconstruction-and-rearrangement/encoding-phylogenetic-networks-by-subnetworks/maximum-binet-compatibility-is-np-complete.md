# Maximum binet compatibility is NP-complete

This page considers the computational complexity of finding, for a set of binary level-1 binets that may not all be displayed together, a binary level-1 network that displays as many of them as possible.

**Setting.** A **binet** is a rooted phylogenetic network with exactly two leaves. A phylogenetic network is **binary** if the root and every tree vertex have out-degree 2 and every reticulation vertex (a vertex of in-degree greater than 1) has in-degree 2 and out-degree 1. A binary network is **level-1** if each of its biconnected components contains at most one reticulation vertex. On $\{x,y\}$ there are exactly three binary level-1 binets: the tree $T(x,y)$, and the two reticulate binets $R(x;y)$ and $R(y;x)$. A network $N$ on $X$ **displays** the binet $N|_{\{x,y\}}$ obtained by restricting to the two leaves. $\mathfrak B(N)$ is the set of all binets it displays, and $N$ displays a set $\mathfrak B$ of binets if $\mathfrak B \subseteq \mathfrak B(N)$. A set of binets is **on $X$** if the union of the leaf sets of its binets is $X$.

**Theorem.** Finding a binary level-1 network displaying the maximum number of binets from a given set is NP-hard. Its decision version MBC asks: given a set $\mathfrak B$ of binary level-1 binets and an integer $k$, is some subset of at least $k$ binets of $\mathfrak B$ displayed by some binary network, equivalently (see [Binary binet compatibility reduces to level 1](binary-binet-compatibility-reduces-to-level-1.md)) by a binary level-1 network? MBC is NP-complete even for *dense* sets, which contain exactly one binet on each pair of distinct elements of $X$.

## Sources

- Leo van Iersel, Vincent Moulton, Eveline de Swart and Taoyang Wu, "Binets: fundamental building blocks for phylogenetic networks", arXiv:1701.08995 (2017), section "Maximum Binet Compatibility", Theorem thm:kBC:hard, <https://doi.org/10.48550/arXiv.1701.08995>. Published version: Bulletin of Mathematical Biology 79 (2017) 1135–1154, <https://doi.org/10.1007/s11538-017-0275-4>.
