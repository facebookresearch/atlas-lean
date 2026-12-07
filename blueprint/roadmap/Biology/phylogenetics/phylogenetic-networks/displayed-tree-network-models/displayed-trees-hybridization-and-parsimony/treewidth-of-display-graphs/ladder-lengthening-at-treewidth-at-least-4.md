# Ladder lengthening at treewidth at least 4

A graph of treewidth at least 4 may contain a ladder, which is a grid of two rows attached to the rest of the graph only at its four corners. This page asks from which length such a ladder can be made longer while the treewidth of the graph stays the same.

**Definitions.** An undirected graph $G$ *contains a ladder of length $k$* if the $2 \times (k+1)$ grid graph is an induced subgraph of $G$ that is attached to the rest of $G$ only through its four corner vertices. To *lengthen* the ladder is to replace it by a ladder of greater length whose four corner vertices keep the same edges to the rest of $G$. A *tree decomposition* of $G$ is a tree whose nodes carry sets of vertices of $G$ (bags), such that every vertex lies in some bag, both ends of every edge lie together in some bag, and the bags that contain any one vertex form a connected subtree. Its width is the largest bag size minus one. The *treewidth* $\mathrm{tw}(G)$ is the least width of a tree decomposition of $G$.

**Theorem.** Let $G$ be an undirected graph. If $\mathrm{tw}(G) \ge 4$ and $G$ has a ladder of length at least $3$, the ladder can be lengthened arbitrarily without changing the treewidth.

## Expansion

Given an optimal tree decomposition of the graph with a short ladder, one constructs a decomposition of the lengthened graph of the same width by locating a small separator inside the ladder and repeating the bags of the middle rungs.

## Sources

- Steven Chaplick, Steven Kelk, Ruben Meuwese, Matus Mihalak and Georgios Stamoulis, "Snakes and Ladders: A Treewidth Story", Lecture Notes in Computer Science (2023), 187–200, <https://doi.org/10.1007/978-3-031-43380-1_14>; numbering as in arXiv:2302.10662: Theorem 2.
