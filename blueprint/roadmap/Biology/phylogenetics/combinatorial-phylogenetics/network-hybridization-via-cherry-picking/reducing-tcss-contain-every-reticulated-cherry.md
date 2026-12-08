# Reducing TCSs contain every reticulated cherry

This page looks at a tree-child network that has a reticulated cherry. It asks which pairs a tree-child sequence must contain if it reduces that network to a single leaf.

**Definitions.** A rooted phylogenetic network on a finite set of taxa $X$ is a directed acyclic graph with a single root. Its leaves (nodes of out-degree $0$) are labelled bijectively by $X$, and its other nodes are tree nodes (in-degree $1$) or reticulations. A reticulation is a node of in-degree greater than $1$ and out-degree $1$. A rooted phylogenetic network on taxa $X$ is *tree-child* if every non-leaf node has a child that is not a reticulation. A pair of leaves $(x,y)$ is a *cherry* if $x,y$ share a parent. It is a *reticulated cherry* if the parent of $x$ is a reticulation and the parent of $y$ is a parent of that reticulation. Both are *reducible pairs*. Reducing $(x,y)$ deletes $x$ (cherry) or the reticulation edge into $x$'s parent (reticulated cherry) and suppresses degree-2 nodes. Reducing a pair that is not reducible leaves the network unchanged. A **tree-child sequence** (TCS) is a sequence of ordered leaf pairs such that the second coordinate of each pair appears later as a first coordinate or as the second coordinate of the last pair, and no first coordinate is reused later as a second coordinate. A TCS $S$ *reduces* a network $N$ if reducing the pairs of $S$ in order turns $N$ into a tree with a single leaf.

**Lemma.** Any TCS reducing a tree-child network $N$ contains every reticulated cherry $(x,y)$ of $N$, that is, it has the ordered pair $(x,y)$ as one of its pairs.

## Sources

- Remie Janssen, Mark Jones, Yukihiro Murakami, "Combining Networks using Cherry Picking Sequences", arXiv:1912.03999 (2019), Section 3.1, Lemma 4, <https://doi.org/10.48550/arXiv.1912.03999>.
