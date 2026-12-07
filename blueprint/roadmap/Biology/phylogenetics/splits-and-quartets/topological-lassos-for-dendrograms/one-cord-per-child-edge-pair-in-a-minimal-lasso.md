# One cord per child-edge pair in a minimal lasso

This page counts, for a minimal topological lasso of a rooted phylogenetic tree, how many of its cords have a given interior vertex as the last common ancestor of their endpoints, and how these cords are spread over the pairs of child edges of that vertex.

**Lassos.** Let $X$ be a finite set with $|X| \ge 3$ and $T$ a rooted phylogenetic $X$-tree (no degree-two vertices except possibly the root). A *cord* is a $2$-subset $ab$ of $X$; for a set $\mathcal L$ of cords covering $X$, let $\Gamma(\mathcal L)$ be the graph on $X$ with edge set $\mathcal L$. Two edge-weighted $X$-trees are $\mathcal L$-isometric if their induced leaf distances agree on all cords of $\mathcal L$. $\mathcal L$ is a **topological lasso** for $T$ if, whenever an equidistant proper edge-weighting of $T$ (a dendrogram) and one of another $X$-tree $T'$ are $\mathcal L$-isometric, $T$ and $T'$ are equivalent; it is **minimal** if no cord can be removed. Here an edge-weighting is *proper* if every interior edge has positive weight, and *equidistant* if all leaves are equally far from the root and the distance from a leaf does not increase along the path from the root to it. $T$ and $T'$ are *equivalent* if some bijection between their vertex sets that is the identity on $X$ is a rooted graph isomorphism.

**Tree terms.** An *interior vertex* of $T$ is a vertex that is not a leaf. The *child edges* of an interior vertex $v$ are the edges at $v$ that do not lie on the path from the root to $v$ (all edges at the root, for the root). The other ends of these edges are the *children* of $v$, and $ch(v)$ is the set of children of $v$. A leaf lies *below* a child edge if the path from the root to that leaf crosses the edge. For distinct leaves $a$ and $b$, their *last common ancestor* $\mathrm{lca}_T(a,b)$ is the vertex farthest from the root that lies on the paths from the root to $a$ and to $b$.

For an interior vertex $v$, the *child-edge graph* $G(\mathcal L,v)$ has the child edges of $v$ as vertices, two being adjacent when some cord $ab \in \mathcal L$ has both on its path. $\mathcal L$ is a topological lasso for $T$ if and only if every $G(\mathcal L,v)$ is a clique.

**Lemma.** Let $\mathcal L$ be a minimal topological lasso for $T$. For every interior vertex $v$ with $|ch(v)|$ children, exactly $\binom{|ch(v)|}{2}$ cords have $v$ as the last common ancestor of their endpoints: for any two child edges of $v$ exactly one cord joins leaves below them.

## Expansion

This combines the clique criterion with minimality: one cord per pair of child edges is needed to make $G(\mathcal L,v)$ complete, and any extra cord at $v$ could be deleted.

## Sources

- Katharina T. Huber, George Kettleborough, "Distinguished minimal topological lassos", arXiv (2013). Section 3, Lemma 3.2. <https://doi.org/10.48550/arXiv.1308.2537>. Published version: SIAM Journal on Discrete Mathematics 29(2) (2015), 940–961, <https://doi.org/10.1137/130927644>; locators above refer to the arXiv version.
