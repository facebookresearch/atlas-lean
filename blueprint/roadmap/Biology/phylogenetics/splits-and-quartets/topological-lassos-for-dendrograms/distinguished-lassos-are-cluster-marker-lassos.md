# Distinguished lassos are cluster marker lassos

This page asks which sets of cords are exactly the distinguished minimal topological lassos of a non-star rooted phylogenetic tree. It describes them through cluster marker maps, which pick one representative leaf for each cluster of the tree.

**Lassos.** Let $X$ be a finite set with $|X| \ge 3$ and $T$ a rooted phylogenetic $X$-tree (no degree-two vertices except possibly the root). A *cord* is a $2$-subset $ab$ of $X$; for a set $\mathcal L$ of cords covering $X$, let $\Gamma(\mathcal L)$ be the graph on $X$ with edge set $\mathcal L$. Two edge-weighted $X$-trees are $\mathcal L$-isometric if their induced leaf distances agree on all cords of $\mathcal L$. $\mathcal L$ is a **topological lasso** for $T$ if, whenever an equidistant proper edge-weighting of $T$ (a dendrogram) and one of another $X$-tree $T'$ are $\mathcal L$-isometric, $T$ and $T'$ are equivalent; it is **minimal** if no cord can be removed. Here an edge-weighting is *proper* if every interior edge has positive weight, and *equidistant* if all leaves are equally far from the root and the distance from a leaf does not increase along the path from the root to it. $T$ and $T'$ are *equivalent* if some bijection between their vertex sets that is the identity on $X$ is a rooted graph isomorphism. An *interior vertex* of $T$ is a vertex that is not a leaf, and $L(v)$ is the set of leaves below $v$. $T$ is *non-degenerate* if it is not a star tree, that is, not every leaf is adjacent to the root.

**Distinguished lassos.** A *block* of a graph is a maximal connected subgraph that has no cut vertex (a vertex whose deletion disconnects it) of its own, and a *block graph* is a graph in which every block is a clique. A graph is *claw-free* if it has no induced subgraph isomorphic to the claw $K_{1,3}$, that is, no vertex with three pairwise non-adjacent neighbours. A minimal topological lasso $\mathcal L$ for $T$ is **distinguished** if $\Gamma(\mathcal L)$ is a claw-free block graph.

**Cluster markers.** Let $\mathrm{cl}(T)$ be the set of clusters $L(v)$ (leaves below $v$) of the interior vertices $v$ other than the root. For a total order $\sigma$ of $X$, the *cluster marker map* $f : \mathrm{cl}(T) \to X$ sends $A$ to the $\sigma$-minimal element of $A \setminus \{f(B) : B \in \mathrm{cl}(T),\ B \subsetneq A\}$; this defines $f$ recursively, starting from the clusters that contain no smaller cluster. For an interior vertex $v$ with leaf children $l_1,\dots,l_k$ and interior children $v_1,\dots,v_p$, let $\mathcal L_{(T,f)}(v)$ consist of the cords $l_il_j$ ($i \ne j$), $f(L(v_i))f(L(v_j))$ ($i \ne j$) and $l_if(L(v_j))$, and let $\mathcal L_{(T,f)} = \bigcup_v \mathcal L_{(T,f)}(v)$ over all interior vertices.

**Theorem.** Let $T$ be non-degenerate (not a star tree). Then a set $\mathcal L$ of cords is a distinguished minimal topological lasso for $T$ if and only if $\mathcal L = \mathcal L_{(T,f)}$ for some total order $\sigma$ of $X$ and its cluster marker map $f$.

## Expansion

Cluster markers make the choice of representative leaves at each vertex canonical.

## Sources

- Katharina T. Huber, George Kettleborough, "Distinguished minimal topological lassos", arXiv (2013). Section 7, Theorem 7.2. <https://doi.org/10.48550/arXiv.1308.2537>. Published version: SIAM Journal on Discrete Mathematics 29(2) (2015), 940–961, <https://doi.org/10.1137/130927644>; locators above refer to the arXiv version.
