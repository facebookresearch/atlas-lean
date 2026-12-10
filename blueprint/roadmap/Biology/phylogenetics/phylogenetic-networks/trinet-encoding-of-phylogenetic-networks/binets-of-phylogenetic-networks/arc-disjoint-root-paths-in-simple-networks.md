# Arc-disjoint root paths in simple networks

This page looks at a simple binary phylogenetic network, which has exactly one non-trivial biconnected component. It asks how the root of the network can reach the lowest vertices of that component.

**Setting.** A phylogenetic network $N$ on a finite set $X$ is a rooted acyclic digraph with leaves bijectively labelled by $X$ and no vertex of in- and out-degree $1$. Its root is its unique vertex of in-degree $0$. An interior vertex is a *tree vertex* if it has in-degree $1$, and a *reticulation* if its in-degree is greater than $1$. $N$ is *binary* if the root and tree vertices have out-degree $2$ and reticulations have in-degree $2$ and out-degree $1$. A vertex $v$ is *below* $u$ if there is a directed path from $u$ to $v$. A vertex of a set $U$ is *lowest* in $U$ if no vertex of $U$ is below it. A *cut vertex* (or *cut arc*) is a vertex (or arc) whose removal disconnects the underlying undirected graph. A *biconnected component* is a maximal subgraph without a cut vertex. It is *non-trivial* if it contains more than one arc. $N$ is *simple* if it contains precisely one non-trivial biconnected component $H$ and no cut arcs other than the ones leaving $H$. Two directed paths are *arc-disjoint* if they share no arc.

**Theorem.** For a simple binary network there are two arc-disjoint directed paths from the root to some lowest vertex of its unique non-trivial biconnected component.

## Sources

- L. van Iersel, V. Moulton, E. de Swart, T. Wu, "Binets: fundamental building blocks for phylogenetic networks", Bulletin of Mathematical Biology 79(5) (2017) 1135–1154, Corollary 1, <https://doi.org/10.1007/s11538-017-0275-4>, PMCID PMC5488434.
