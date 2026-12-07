# Reducing ladders to length 4 preserves treewidth

A graph of any treewidth may contain a ladder, which is a grid of two rows attached to the rest of the graph only at its four corners. This page asks for one constant length, the same for all graphs, to which every ladder can be shortened without changing the treewidth, and whether that constant can be smaller.

**Definitions.** An undirected graph $G$ *contains a ladder of length $k$* if the $2 \times (k+1)$ grid graph is an induced subgraph of $G$ that is attached to the rest of $G$ only through its four corner vertices. To *lengthen* the ladder is to replace it by a ladder of greater length whose four corner vertices keep the same edges to the rest of $G$. To *shorten* or *reduce* it is the reverse operation. A *tree decomposition* of $G$ is a tree whose nodes carry sets of vertices of $G$ (bags), such that every vertex lies in some bag, both ends of every edge lie together in some bag, and the bags that contain any one vertex form a connected subtree. Its width is the largest bag size minus one. The *treewidth* $\mathrm{tw}(G)$ is the least width of a tree decomposition of $G$.

**Theorem.** For every graph $G$ (any treewidth), if $G$ has a ladder of length at least $4$, the ladder can be lengthened arbitrarily without changing the treewidth. Equivalently, reducing every ladder of $G$ to length $4$ preserves $\mathrm{tw}(G)$. The constant $4$ is best possible: there are graphs in which shortening a ladder to length $3$ lowers the treewidth.

## Expansion

An earlier result gave a ladder-length threshold $f(k)$ depending on the treewidth $k$, derived from forbidden-minor theory. The point here is a universal constant. Given an optimal tree decomposition of the graph with a short ladder, one constructs a decomposition of the lengthened graph of the same width by locating a small separator inside the ladder (a "buffer" square at each end blocks separators that cut across the ladder in the wrong place) and repeating the bags of the middle rungs.

## Sources

- Steven Chaplick, Steven Kelk, Ruben Meuwese, Matus Mihalak and Georgios Stamoulis, "Snakes and Ladders: A Treewidth Story", Lecture Notes in Computer Science (2023), 187–200, <https://doi.org/10.1007/978-3-031-43380-1_14>; numbering as in arXiv:2302.10662: Theorem 3, with tightness in Section 1 and Fig. 3.
