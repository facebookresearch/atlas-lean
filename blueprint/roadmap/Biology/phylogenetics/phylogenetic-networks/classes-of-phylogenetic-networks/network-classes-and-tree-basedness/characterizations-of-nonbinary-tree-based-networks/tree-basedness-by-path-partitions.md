# Tree-basedness by path partitions

This page lists equivalent ways to test whether an arbitrary, possibly nonbinary, phylogenetic network is tree-based. The tests use antichains, chain and path partitions of its vertex set, and matchings in its bipartite representation.

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). The vertices in $X$ are the *leaves*. We write $N=(V,A)$ with vertex set $V$ and arc set $A$, and $|V|$ and $|X|$ are the numbers of vertices and leaves. A *phylogenetic $X$-tree* is a phylogenetic network on $X$ with no reticulations. $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point. The *attachment points* are the new vertices created by subdividing, and the subdivided $T$ is a *support tree*. Paths are directed paths of $N$, and paths are *vertex-disjoint* if no vertex lies on two of them. An *antichain* is a set of vertices no two of which are joined by a directed path. A *chain* is a set of vertices any two of which are joined by a directed path. For a digraph $D=(V,A)$ let $\mathcal G_D$ be its bipartite representation, with two copies $V_1,V_2$ of $V$ and an edge $\{u,v\}$, with $u\in V_1$ and $v\in V_2$, for each arc $(u,v)\in A$. A *matching* is a set of edges no two of which share an end vertex, and its size is its number of edges.

**Theorem.** For a phylogenetic network $N=(V,A)$ on $X$ the following are equivalent:

1. $N$ is tree-based;
2. $N$ has an antichain $A'\subseteq V$ and a partition of $V$ into $|A'|$ chains, each forming a path of $N$ that ends at a leaf;
3. for every $U\subseteq V$ there are vertex-disjoint paths ending at leaves such that each element of $U$ lies on exactly one of them;
4. $V$ can be partitioned into vertex-disjoint paths each ending at a leaf;
5. $\mathcal G_N$ has a matching of size $|V|-|X|$.

## Expansion

A support tree assigns to each non-leaf vertex one outgoing tree arc to follow, so following these arcs partitions $V$ into paths ending at leaves; conversely such a path partition, with each path's first vertex attached by its incoming arc, is a spanning tree with leaves in $X$. A matching in $\mathcal G_N$ picks for each vertex at most one successor and one predecessor, and has size $|V|-|X|$ exactly when every non-leaf vertex has a successor, i.e. a path partition.

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 3 "Characterisations and metrics", subsection "Generalising tree-based characterisations", Theorem `teo:f-s-s charact` (proof in the Appendix), <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
