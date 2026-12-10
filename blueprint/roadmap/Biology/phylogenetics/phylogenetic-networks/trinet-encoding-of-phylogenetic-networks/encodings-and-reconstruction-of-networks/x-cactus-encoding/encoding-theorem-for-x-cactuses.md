# Encoding theorem for X-cactuses

This page asks which sets of circular partitions of a taxon set $X$ arise from $X$-cactuses, the cactus-shaped phylogenetic networks. It also asks whether such a set determines its $X$-cactus.

**Setting.** An *$X$-cactus* $\mathcal N$ is a connected graph in which every edge lies in at most one cycle (a cactus), together with a labeling of vertices by a finite set $X$ of taxa such that every vertex of degree at most two carries at least one label. Two $X$-cactuses are *isomorphic* if a graph isomorphism between them sends the vertex labelled by each taxon to the vertex labelled by that taxon.

A *partition* of $X$ is a set of at least two nonempty, pairwise disjoint proper subsets of $X$ (its *parts* or *blocks*) whose union is $X$. A *circular partition* of $X$ is a partition together with a circular ordering of its blocks, and its *underlying partition* is that partition without the ordering.

Deleting a cut edge splits $X$ into a bipartition. Deleting the edges of a cycle splits $X$ into the label sets of the components hanging off the cycle, and the cycle orders these blocks cyclically, giving a circular partition of $X$. Let $\mathcal C(\mathcal N)$ be the set of all circular partitions arising from the cut edges and cycles of $\mathcal N$ (a bipartition is a circular partition with two blocks). For the $X$-cactus whose graph is a single vertex, $\mathcal C(\mathcal N)$ is empty.

**Theorem.** A set $\mathcal C$ of circular partitions of $X$ equals $\mathcal C(\mathcal N)$ for some $X$-cactus $\mathcal N$ if and only if every two distinct members of $\mathcal C$ are compatible, meaning that their underlying partitions $\pi,\pi'$ are strongly compatible: some part $A\in\pi$ and part $B\in\pi'$ have $A\cup B=X$ (no condition is placed on the circular orders). If such an $\mathcal N$ exists it is unique up to isomorphism.

## Expansion

This is the cactus analogue of the splits-equivalence theorem: an $X$-tree is determined by its pairwise compatible splits. For partitions with more than two blocks, compatibility alone yields a semi-tree representation. The circular orders then pin down how each cycle is wired, and compatibility of the orders of two cycles guarantees they can be realized in the same cactus.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Encoding and ordering X-cactuses", Advances in Applied Mathematics 142 (2023), 102414, <https://doi.org/10.1016/j.aam.2022.102414>; numbering as in arXiv:2109.03183: Theorem 3.3.
