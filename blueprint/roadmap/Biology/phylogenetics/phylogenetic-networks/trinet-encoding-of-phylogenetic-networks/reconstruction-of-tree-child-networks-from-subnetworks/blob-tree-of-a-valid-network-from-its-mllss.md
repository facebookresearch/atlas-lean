# Blob tree of a valid network from its MLLSs

This page asks which leaf sets label the nodes of the blob tree of a valid phylogenetic network, and whether that blob tree can be recovered from the blob trees of the network's maximum lower-level subnetworks.

**Definitions.** A (binary) phylogenetic network on a leaf set $X$ is a rooted directed acyclic graph whose leaves (indegree $1$, outdegree $0$) are bijectively labeled by $X$ and whose other non-root nodes are tree nodes (indegree $1$, outdegree $2$) or reticulations (indegree $2$, outdegree $1$); all networks below are binary. A **blob** is a biconnected component, or a tree node that is in no biconnected component. A network is **level-$k$** ($\mathrm{lvl}(N) = k$) if the maximum number of reticulations in a blob is $k$. Deleting a reticulation edge and cleaning up (suppressing indegree-1 outdegree-1 nodes and removing redundant parts) gives a subnetwork, called a **maximum subnetwork**; the deletion is **valid** if the result has exactly $2$ nodes and $3$ edges fewer, and a network is **valid** if all its reticulation edges are. A **maximum lower-level subnetwork** (MLLS) of a level-$k$ network $N$ is obtained by deleting one reticulation edge from every level-$k$ blob; $\mathcal N^{\mathrm{mlls}}(N)$ is the set of them, and $N^{\mathrm{mlls}}$ denotes one of them. The **leaf-descendant set** of a node is the set of leaves below it. The **blob tree** $\mathrm{BT}(N)$ is obtained from $N$ by collapsing every blob to a single node, labeling that node by its leaf-descendant set, and removing the leaves; its nodes are called **blob nodes**. A set of objects is **reconstructible from** some data if it is determined by that data.

**Theorem (Theorems 2 and 3).** For a valid level-$k$ network $N$ with $k \ge 1$, a set $A \subseteq X$ is a node of the blob tree $\mathrm{BT}(N)$ if and only if it is a blob node of $\mathrm{BT}(N^{\mathrm{mlls}})$ for every MLLS; hence $\mathrm{BT}(N)$, the Hasse diagram under inclusion of these common sets, is reconstructible from $\mathcal N^{\mathrm{mlls}}(N)$.

## Expansion

Single valid deletions preserve which leaf sets hang below cut-vertices of the network, so blob nodes survive in every maximum subnetwork, while a set that is not a blob node is broken by deleting a suitable edge of the smallest enclosing blob (Theorems 1-2).

## Sources

- Y. Murakami, L. van Iersel, R. Janssen, M. Jones, V. Moulton, "Reconstructing Tree-Child Networks from Reticulate-Edge-Deleted Subnetworks", Bulletin of Mathematical Biology 81(10) (2019) 3823, Sect. 3 (Blob Trees), Theorems 2 and 3, <https://doi.org/10.1007/s11538-019-00641-w>, PMCID PMC6764941.
