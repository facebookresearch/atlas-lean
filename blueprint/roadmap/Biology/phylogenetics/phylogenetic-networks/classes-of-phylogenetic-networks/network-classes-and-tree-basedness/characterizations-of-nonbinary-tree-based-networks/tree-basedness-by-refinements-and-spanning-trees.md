# Tree-basedness by refinements and spanning trees

This page asks how the tree-basedness of a phylogenetic network that need not be binary relates to the tree-basedness of its binary refinements and to its rooted spanning trees.

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). The vertices in $X$ are the *leaves*. $N$ is *binary* if every tree vertex has out-degree two and every reticulation has in-degree two. A *phylogenetic $X$-tree* is a phylogenetic network on $X$ with no reticulations. $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point. The *attachment points* are the new vertices created by subdividing, and the subdivided $T$ is a *support tree*. A *binary refinement* of $N$ is a binary phylogenetic network $N'$ on $X$ such that $N$ is obtained from $N'$ by a sequence of arc contractions. A *rooted spanning tree* of $N$ is a subgraph of $N$ that contains every vertex of $N$ and is a rooted tree with all its arcs directed away from its root.

**Lemma.** $N$ is tree-based if and only if some binary refinement of $N$ is tree-based, if and only if $N$ has a rooted spanning tree with the same root whose leaves all lie in $X$. (A tree-based network may also have binary refinements that are not tree-based.)

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 2.1 "Tree-based networks", Lemma `lemeqz` and the remark after it, <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
