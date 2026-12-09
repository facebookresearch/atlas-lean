# Some level-4 networks are not planar

This page asks whether level-4 rooted phylogenetic networks on a leaf set with at least two elements are always planar. Level-4 networks are binary networks that become trees after deleting at most four arcs from each biconnected component.

**Definitions.** Let $X$ be a finite set with $|X| \ge 2$. A *rooted phylogenetic network* on $X$ is an acyclic digraph with a single source $\rho$ (the root), sink set $X$, and no vertex of in-degree $1$ and out-degree $1$. It is *planar* if the digraph has a drawing in the plane in which no two arcs intersect except at common endpoints. Write $\mathcal{P}_p(X)$ for the class of planar networks on $X$. A network is *binary* if the root has out-degree $2$, the leaves have in-degree $1$, and every other vertex has either in-degree $1$ and out-degree $2$, or in-degree $2$ and out-degree $1$. A *biconnected component* is a maximal subgraph without a cut vertex, where a cut vertex is a vertex whose removal disconnects the graph. A binary network is *level-$k$* if it becomes a tree after deleting at most $k$ arcs from each biconnected component. $\mathcal{L}_k(X)$ is the class of level-$k$ networks on $X$.

**Theorem.** For every finite set $X$ with $|X| \ge 2$, $\mathcal{L}_4(X) \not\subseteq \mathcal{P}_p(X)$, that is, some level-4 network on $X$ is not planar.

## Sources

- Vincent Moulton and Taoyang Wu, "Planar Rooted Phylogenetic Networks", *IEEE/ACM Transactions on Computational Biology and Bioinformatics* 20 (2023), 1289–1297, <https://doi.org/10.1109/tcbb.2022.3185670>. Preprint version: arXiv:2203.10156 (2022), Theorem 4.1(iv), <https://doi.org/10.48550/arXiv.2203.10156>.
