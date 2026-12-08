# Level and tier measures agree on simple networks

This page looks at simple proper unrooted phylogenetic networks, which have at most one non-trivial blob. It asks how the minimum level and the minimum tier of their support networks compare.

**Setting.** An unrooted phylogenetic network $N$ on leaf set $X$, $|X|\ge2$, is a connected graph whose leaves are labelled by $X$ and whose interior vertices have degree at least three. $N$ is *proper* if every connected component left after removing a cut edge or a cut vertex of $N$ contains a leaf. A *support network* of $N$ is a connected subgraph of $N$ that contains all vertices of $N$ and whose leaf set is $X$. The *tier* of a connected graph is the minimal number of edges whose deletion turns it into a tree. A *blob* is a maximal connected subgraph without a cut edge, and it is *trivial* if it consists of one vertex. A network is *simple* if it has at most one non-trivial blob. The *level* of a graph is the maximal tier of its blobs. Let $\tau(N)$ be the minimum tier of a support network contained in $N$. The level-based measure $\lambda(N)$ is the minimum level of a support network contained in $N$.

**Proposition.** For proper simple $N$ with $|X|\ge2$, the level-based measure satisfies $\lambda(N)=\tau(N)$: the bound $\lambda(N)\le\tau(N)$ holds with equality for simple networks.

## Sources

- Mareike Fischer and Andrew Francis, "How tree-based is my network? Proximity measures for unrooted phylogenetic networks", arXiv:1906.06163 (2019), Proposition 4.3, <https://doi.org/10.48550/arXiv.1906.06163>.
