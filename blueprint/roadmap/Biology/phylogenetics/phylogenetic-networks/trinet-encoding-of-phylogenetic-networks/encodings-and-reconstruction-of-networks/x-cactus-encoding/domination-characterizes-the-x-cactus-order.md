# Domination characterizes the X-cactus order

This page compares the contraction order on $X$-cactuses with their encodings by circular partitions. It asks how the order between two $X$-cactuses can be read off from the sets of circular partitions that they induce.

**Setting.** An *$X$-cactus* is a connected graph in which every edge lies in at most one cycle (a cactus), together with a labeling of vertices by a finite set $X$ of taxa such that every vertex of degree at most two carries at least one label. Here $|X|$ is the number of taxa. An $X$-cactus is *trivial* if its graph is a single vertex, and a cycle of length $3$ is *tiny*.

A *partition* of $X$ is a set of at least two nonempty, pairwise disjoint proper subsets of $X$ (its *blocks*) whose union is $X$. A *circular partition* of $X$ is a partition together with a circular ordering of its blocks. Deleting a cut edge splits $X$ into a bipartition. Deleting the edges of a cycle splits $X$ into the label sets of the components hanging off the cycle, and the cycle orders these blocks cyclically, giving a circular partition of $X$. For an $X$-cactus $\mathcal N$, let $\mathcal C(\mathcal N)$ be the set of all circular partitions arising from the cut edges and cycles of $\mathcal N$ (a bipartition is a circular partition with two blocks).

A *contraction* of a non-trivial $X$-cactus either contracts an edge not on a tiny cycle (identifying its ends and merging their labels) or replaces a tiny cycle by a single vertex carrying the union of its labels and adjacent to all former neighbours of the cycle. For $X$-cactuses $\mathcal N$ and $\mathcal N'$, put $\mathcal N \le \mathcal N'$ when $\mathcal N$ is obtained from $\mathcal N'$ by a (possibly empty) sequence of contractions, up to isomorphism.

For circular partitions, $\sigma' \preceq \sigma$ if $\sigma' = \sigma$, or $\sigma'$ has at least three blocks and arises from $\sigma$ by repeatedly merging two cyclically adjacent blocks. A set $\mathcal C$ of circular partitions is *dominated* by $\mathcal C'$ if there is an injective map $\phi : \mathcal C \to \mathcal C'$ with $\sigma \preceq \phi(\sigma)$ for all $\sigma$ (the empty set is dominated by every set).

**Theorem.** For $|X| \ge 2$ and any two $X$-cactuses $\mathcal N$ and $\mathcal N'$, $\mathcal N \le \mathcal N'$ if and only if $\mathcal C(\mathcal N)$ is dominated by $\mathcal C(\mathcal N')$.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Encoding and ordering X-cactuses", Advances in Applied Mathematics 142 (2023), 102414, <https://doi.org/10.1016/j.aam.2022.102414>; numbering as in arXiv:2109.03183: Theorem 5.1.
