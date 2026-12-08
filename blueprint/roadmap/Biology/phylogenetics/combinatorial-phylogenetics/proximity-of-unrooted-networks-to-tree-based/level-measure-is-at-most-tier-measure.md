# Level measure is at most tier measure

This page compares two measures of how far a proper unrooted phylogenetic network is from being tree-based. The first is the minimum level of a support network of the network. The second is the minimum tier of a support network of the network.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$, $|X|\ge2$, is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $N$ is *proper* if every connected component left after removing a cut edge or a cut vertex of $N$ contains a leaf. A *support network* of $N$ is a connected subgraph of $N$ that contains all vertices of $N$ and whose leaf set is $X$. The *tier* of a connected graph is the minimal number of edges whose deletion turns it into a tree. A *blob* is a maximal connected subgraph without a cut edge. The *level* of a graph is the maximal tier of its blobs. Let $\tau(N)$ be the minimum tier of a support network contained in $N$ (a tier-$0$ support network is a support tree). The level-based measure $\lambda(N)$ is the minimum level of a support network contained in $N$.

**Theorem.** For proper $N$ with $|X|\ge2$, the level-based measure $\lambda(N)$ satisfies $\lambda(N)\le\tau(N)$.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Theorem 4.1, <https://doi.org/10.48550/arXiv.1906.06163>.
