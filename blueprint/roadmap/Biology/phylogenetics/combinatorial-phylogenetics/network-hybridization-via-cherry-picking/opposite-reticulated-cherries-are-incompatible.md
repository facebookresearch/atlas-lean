# Opposite reticulated cherries are incompatible

This page looks at two tree-child networks on the same taxa that have reticulated cherries on the same two leaves, but in opposite orders. It asks whether one tree-child network can display both of them.

**Definitions.** A rooted phylogenetic network on a finite set of taxa $X$ is a directed acyclic graph with a single root. Its leaves (nodes of out-degree $0$) are labelled bijectively by $X$, and its other nodes are tree nodes (in-degree $1$) or reticulations. A reticulation is a node of in-degree greater than $1$ and out-degree $1$, and a reticulation edge is an edge into a reticulation. A rooted phylogenetic network on taxa $X$ is *tree-child* if every non-leaf node has a child that is not a reticulation. A pair of leaves $(x,y)$ is a *reticulated cherry* if the parent of $x$ is a reticulation and the parent of $y$ is a parent of that reticulation. A network $N$ *displays* $N'$ if $N'$ is obtained from $N$ by deleting reticulation edges, removing leaves, suppressing degree-2 nodes and contracting edges.

**Lemma.** Let $N_1,N_2$ be tree-child networks on the same taxa $X$, and let $x,y$ be leaves. If $N_1$ has the reticulated cherry $(x,y)$ and $N_2$ has $(y,x)$, no tree-child network displays both.

## Sources

- Remie Janssen, Mark Jones, Yukihiro Murakami, "Combining Networks using Cherry Picking Sequences", arXiv:1912.03999 (2019), Section 3.1, Lemma 5, <https://doi.org/10.48550/arXiv.1912.03999>.
