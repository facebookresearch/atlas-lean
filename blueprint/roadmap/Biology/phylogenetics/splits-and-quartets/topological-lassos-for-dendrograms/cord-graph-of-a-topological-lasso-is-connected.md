# Cord graph of a topological lasso is connected

This page asks whether the graph that a topological lasso of a rooted phylogenetic tree forms on the leaves is connected. It also asks whether the same holds for the part of that graph on the leaves below each vertex of the tree.

**Lassos.** Let $X$ be a finite set with $|X| \ge 3$ and $T$ a rooted phylogenetic $X$-tree (no degree-two vertices except possibly the root). A *cord* is a $2$-subset $ab$ of $X$; for a set $\mathcal L$ of cords covering $X$, let $\Gamma(\mathcal L)$ be the graph on $X$ with edge set $\mathcal L$. Two edge-weighted $X$-trees are $\mathcal L$-isometric if their induced leaf distances agree on all cords of $\mathcal L$. $\mathcal L$ is a **topological lasso** for $T$ if, whenever an equidistant proper edge-weighting of $T$ (a dendrogram) and one of another $X$-tree $T'$ are $\mathcal L$-isometric, $T$ and $T'$ are equivalent. Here an edge-weighting is *proper* if every interior edge has positive weight, and *equidistant* if all leaves are equally far from the root and the distance from a leaf does not increase along the path from the root to it. $T$ and $T'$ are *equivalent* if some bijection between their vertex sets that is the identity on $X$ is a rooted graph isomorphism.

**Leaves below a vertex.** For a vertex $v$ of $T$ that is not a leaf, $L(v)$ is the set of leaves below $v$, that is, the leaves other than $v$ whose path from the root passes through $v$. For a leaf $v$, $L(v) = \{v\}$. For every vertex $v$ of $T$, $\Gamma_v(\mathcal L)$ is the subgraph of $\Gamma(\mathcal L)$ induced by $L(v)$.

**Proposition.** Let $\mathcal L$ be a topological lasso for $T$. Then for every vertex $v$ of $T$ the graph $\Gamma_v(\mathcal L)$ is connected. In particular $\Gamma(\mathcal L)$ is connected.

## Sources

- Katharina T. Huber, George Kettleborough, "Distinguished minimal topological lassos", arXiv (2013). Section 3, Proposition 3.3. <https://doi.org/10.48550/arXiv.1308.2537>. Published version: SIAM Journal on Discrete Mathematics 29(2) (2015), 940–961, <https://doi.org/10.1137/130927644>; locators above refer to the arXiv version.
