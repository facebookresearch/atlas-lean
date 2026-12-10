# Block-graph lasso blocks match interior vertices

This page concerns minimal topological lassos of a rooted phylogenetic tree whose cord graph on the leaves is a block graph. It asks how the blocks of that graph relate to the interior vertices of the tree and to the child-edge graphs of those vertices.

**Lassos.** Let $X$ be a finite set with $|X| \ge 3$ and $T$ a rooted phylogenetic $X$-tree (no degree-two vertices except possibly the root). A *cord* is a $2$-subset $ab$ of $X$; for a set $\mathcal L$ of cords covering $X$, let $\Gamma(\mathcal L)$ be the graph on $X$ with edge set $\mathcal L$. Two edge-weighted $X$-trees are $\mathcal L$-isometric if their induced leaf distances agree on all cords of $\mathcal L$. $\mathcal L$ is a **topological lasso** for $T$ if, whenever an equidistant proper edge-weighting of $T$ (a dendrogram) and one of another $X$-tree $T'$ are $\mathcal L$-isometric, $T$ and $T'$ are equivalent; it is **minimal** if no cord can be removed. Here an edge-weighting is *proper* if every interior edge has positive weight, and *equidistant* if all leaves are equally far from the root and the distance from a leaf does not increase along the path from the root to it. $T$ and $T'$ are *equivalent* if some bijection between their vertex sets that is the identity on $X$ is a rooted graph isomorphism.

**Tree terms.** An *interior vertex* of $T$ is a vertex that is not a leaf. The *child edges* of an interior vertex $v$ are the edges at $v$ that do not lie on the path from the root to $v$ (all edges at the root, for the root). For a set $Y \subseteq X$ of at least two leaves, its *last common ancestor* $\mathrm{lca}_T(Y)$ is the vertex farthest from the root that lies on the path from the root to every element of $Y$.

For an interior vertex $v$, the *child-edge graph* $G(\mathcal L,v)$ has the child edges of $v$ as vertices, two being adjacent when some cord $ab \in \mathcal L$ has both on its path. $\mathcal L$ is a topological lasso for $T$ if and only if every $G(\mathcal L,v)$ is a clique.

**Blocks.** A *cut vertex* of a graph is a vertex whose deletion disconnects the graph. A *block* of a graph is a maximal connected subgraph that has no cut vertex of its own, and $V(B)$ is the vertex set of a block $B$. A **block graph** is a graph in which every block (every 2-connected component) is a clique.

**Theorem.** Let $\mathcal L$ be a minimal topological lasso for $T$ such that $\Gamma(\mathcal L)$ is a **block graph** (every 2-connected component is a clique). Then for each interior vertex $v$ there is a unique block $B_v$ with $v = \mathrm{lca}_T(V(B_v))$; the map $v \mapsto B_v$ is a bijection between interior vertices of $T$ and blocks of $\Gamma(\mathcal L)$, and each block $B$ is isomorphic to the child-edge graph of $\mathrm{lca}_T(V(B))$.

## Expansion

If $\Gamma(\mathcal L)$ is a block graph, the cords realizing the clique at $v$ pass through distinct leaves chosen once per child subtree (Proposition 4.1), so they form one block whose last common ancestor is $v$, which gives the bijection.

## Sources

- Katharina T. Huber, George Kettleborough, "Distinguished minimal topological lassos", arXiv (2013). Section 4, Theorem 4.2 (unique block $B_v$) and Corollary 4.3 (bijection and isomorphism to child-edge graphs). <https://doi.org/10.48550/arXiv.1308.2537>. Published version: SIAM Journal on Discrete Mathematics 29(2) (2015), 940–961, <https://doi.org/10.1137/130927644>; locators above refer to the arXiv version.
