# Minimal topological lassos become distinguished

This page asks whether an arbitrary minimal topological lasso of a non-star rooted phylogenetic tree can be rewritten, keeping minimality at every step, into one whose cord graph on the leaves has a particularly simple shape, namely a claw-free block graph.

**Lassos.** Let $X$ be a finite set with $|X| \ge 3$ and $T$ a rooted phylogenetic $X$-tree (no degree-two vertices except possibly the root). A *cord* is a $2$-subset $ab$ of $X$; for a set $\mathcal L$ of cords covering $X$, let $\Gamma(\mathcal L)$ be the graph on $X$ with edge set $\mathcal L$. Two edge-weighted $X$-trees are $\mathcal L$-isometric if their induced leaf distances agree on all cords of $\mathcal L$. $\mathcal L$ is a **topological lasso** for $T$ if, whenever an equidistant proper edge-weighting of $T$ (a dendrogram) and one of another $X$-tree $T'$ are $\mathcal L$-isometric, $T$ and $T'$ are equivalent; it is **minimal** if no cord can be removed. Here an edge-weighting is *proper* if every interior edge has positive weight, and *equidistant* if all leaves are equally far from the root and the distance from a leaf does not increase along the path from the root to it. $T$ and $T'$ are *equivalent* if some bijection between their vertex sets that is the identity on $X$ is a rooted graph isomorphism. An *interior vertex* of $T$ is a vertex that is not a leaf. $T$ is *non-degenerate* if it is not a star tree, that is, not every leaf is adjacent to the root.

**Block graphs and claws.** A *cut vertex* of a graph is a vertex whose deletion disconnects the graph. A *block* of a graph is a maximal connected subgraph that has no cut vertex of its own, and a **block graph** is a graph in which every block is a clique. A graph is *claw-free* if it has no induced subgraph isomorphic to the claw $K_{1,3}$, that is, no vertex with three pairwise non-adjacent neighbours. A minimal topological lasso $\mathcal L$ for $T$ is **distinguished** if $\Gamma(\mathcal L)$ is a claw-free block graph.

**Theorem.** Let $T$ be non-degenerate. Then every minimal topological lasso can be transformed, through a sequence of minimal topological lassos processed vertex by vertex along an ordering of the interior vertices ending at the root, into a **distinguished** minimal topological lasso $\mathcal L^*$, i.e. one for which $\Gamma(\mathcal L^*)$ is a claw-free block graph. On the way, the sequence reaches a minimal topological lasso $\mathcal L^\dagger$ for which $\Gamma(\mathcal L^\dagger)$ is a block graph, and $\mathcal L^*$ is obtained from $\mathcal L^\dagger$.

## Expansion

Transforming a minimal lasso into a distinguished one rewires cords at each vertex so that every block becomes a clique on representatives without creating induced claws.

## Sources

- Katharina T. Huber, George Kettleborough, "Distinguished minimal topological lassos", arXiv (2013). Section 5, Theorem 5.2. <https://doi.org/10.48550/arXiv.1308.2537>. Published version: SIAM Journal on Discrete Mathematics 29(2) (2015), 940–961, <https://doi.org/10.1137/130927644>; locators above refer to the arXiv version.
