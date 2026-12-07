# Binets determine level-1 reticulation number

The binets of a binary level-1 network do not always determine the network. This page asks whether they still determine its number of reticulations, which counts its reticulate evolutionary events.

**Setting.** A **binet** is a rooted phylogenetic network with exactly two leaves. A phylogenetic network is **binary** if the root and every tree vertex have out-degree 2 and every reticulation vertex has in-degree 2 and out-degree 1. A **reticulation** (reticulation vertex) is an interior vertex of in-degree greater than 1. A binary network is **level-1** if each of its biconnected components contains at most one reticulation. A network $N$ on $X$ **displays** the binet $N|_{\{x,y\}}$ obtained by restricting to the two leaves $x,y \in X$, and $\mathfrak B(N)$ is the set of all binets it displays.

**Theorem.** If $N_1, N_2$ are binary level-1 networks on $X$ with $\mathfrak B(N_1) = \mathfrak B(N_2)$, then they have the same number of reticulations.

## Expansion

The reticulation count is read off after replacing every cycle by a 3-cycle without changing the displayed binets.

## Sources

- Leo van Iersel, Vincent Moulton, Eveline de Swart and Taoyang Wu, "Binets: fundamental building blocks for phylogenetic networks", arXiv:1701.08995 (2017), section "Binets determine the number of reticulations of a binary level-1 network", Theorem thm:retic, <https://doi.org/10.48550/arXiv.1701.08995>. Published version: Bulletin of Mathematical Biology 79 (2017) 1135–1154, <https://doi.org/10.1007/s11538-017-0275-4>.
