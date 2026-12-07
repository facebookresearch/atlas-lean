# Polynomial-time tree-child reconstruction

This page asks how fast a level-$k$ tree-child network with $k \ge 2$ can be rebuilt from its set of maximum lower-level subnetworks, and how to decide whether a given set of networks is the set of maximum lower-level subnetworks of such a network.

**Definitions.** A (binary) phylogenetic network on a leaf set $X$ is a rooted directed acyclic graph whose leaves (indegree $1$, outdegree $0$) are bijectively labeled by $X$ and whose other non-root nodes are tree nodes (indegree $1$, outdegree $2$) or reticulations (indegree $2$, outdegree $1$); all networks below are binary. It is **tree-child** if every non-leaf node has a child that is a tree node or a leaf, and **level-$k$** if the maximum number of reticulations in a blob (biconnected component) is $k$. Deleting a reticulation edge and cleaning up (suppressing indegree-1 outdegree-1 nodes and removing redundant parts) gives a subnetwork. A **maximum lower-level subnetwork** (MLLS) of a level-$k$ network $N$ is obtained by deleting one reticulation edge from every level-$k$ blob; $\mathcal N^{\mathrm{mlls}}(N)$ is the set of them. A **pendant subnetwork** is the part of a network below a node that is joined to the rest of the network only through that node's incoming edge. **Algorithm 1** (TCMLLS-Reconstruction) takes a set $\mathcal T$ of networks, collapses every maximal pendant subnetwork common to all of them to a single leaf, finds a lowest level-$k$ blob from their blob trees, reinserts the missing reticulation edge of that blob at a reticulated cherry in every network, and recurses until all networks are isomorphic, then restores the collapsed parts. Here $|\mathcal T|$ is the number of networks in $\mathcal T$ and $|X|$ is the number of leaves.

**Theorem (Theorem 7).** For a level-$k$ tree-child network $N$ with $k \ge 2$, Algorithm 1 recovers $N$ from $\mathcal T = \mathcal N^{\mathrm{mlls}}(N)$ in time $O(|\mathcal T|\,|X|^3 / k)$. Run on an arbitrary input set $\mathcal T$, it also decides whether such a network exists: if it fails to output a network, or outputs a network $N$ with $\mathcal N^{\mathrm{mlls}}(N) \ne \mathcal T$ (a check costing $O(|\mathcal T|^2 |X|^2)$ time), then no level-$k$ tree-child network with $k \ge 2$ has $\mathcal T$ as its set of MLLSs.

## Expansion

The algorithm repeatedly collapses maximal common pendant subnetworks to leaves and rebuilds one level-$k$ blob per recursive call; since each such blob has at least $k + 1$ outgoing edges there are at most $|X|/k$ calls.

## Sources

- Y. Murakami, L. van Iersel, R. Janssen, M. Jones, V. Moulton, "Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted Subnetworks", Bulletin of Mathematical Biology 81(10) (2019) 3823, Sect. 6, Theorem 7, <https://doi.org/10.1007/s11538-019-00641-w>, PMCID PMC6764941.
