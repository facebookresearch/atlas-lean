# Antichain-to-leaf property for temporal networks

This page asks whether the antichain-to-leaf property, a disjoint-paths condition on antichains, decides whether a temporal phylogenetic network, binary or not, is tree-based.

**Setting.** A rooted **phylogenetic network** on $X$ is a rooted acyclic digraph without parallel arcs whose root has out-degree at least one, whose vertices of out-degree zero are exactly $X$ (each of in-degree one), and whose other vertices are either *tree vertices* (in-degree one, out-degree at least two) or *reticulations* (in-degree at least two, out-degree one). The vertices in $X$ are the *leaves*, and $V$ is the vertex set. An arc into a reticulation is a *reticulation arc*, and every other arc is a *tree arc*. An *omnian* is a non-leaf vertex all of whose children are reticulations. $N$ is *binary* if every tree vertex has out-degree two and every reticulation has in-degree two. A *binary refinement* of $N$ is a binary network from which $N$ is obtained by arc contractions. A *phylogenetic $X$-tree* is a phylogenetic network on $X$ with no reticulations. $N$ is **tree-based** if it is obtained from a phylogenetic $X$-tree $T$ (the base tree) by subdividing arcs and adding linking arcs between attachment points, or from a non-leaf vertex of $T$ to an attachment point. The *attachment points* are the new vertices created by subdividing, and the subdivided $T$ is a *support tree*. An *antichain* is a set of vertices no two of which are joined by a directed path, and paths are *vertex-disjoint* if no vertex lies on two of them. $N$ is *temporal* if some $\lambda:V\to\mathbb R$ increases strictly along tree arcs and is constant along reticulation arcs. $N$ has the *antichain-to-leaf property* if every antichain of $k$ vertices is joined to leaves by $k$ vertex-disjoint paths.

**Theorem.** A temporal phylogenetic network is tree-based if and only if it satisfies the antichain-to-leaf property.

## Expansion

For temporal networks the proof inducts on vertices: children of the root are tree vertices, the earliest layer is contracted into the root, and Hall's theorem applied to omnians in that layer extends a support tree of the contracted network. Nonbinary temporal networks need not have temporal binary refinements, so the binary result cannot be invoked directly.

## Sources

- Joan Carles Pons, Charles Semple and Mike Steel, "Tree-based networks: characterisations, metrics, and support trees", arXiv (2017), Section 3 "Characterisations and metrics", subsection "Characterising temporal tree-based networks", Theorem `temporalthm` and the remark after it, <https://doi.org/10.48550/arXiv.1710.07836> Published version: Journal of Mathematical Biology 78 (2018) 899–918, <https://doi.org/10.1007/s00285-018-1296-9>.
