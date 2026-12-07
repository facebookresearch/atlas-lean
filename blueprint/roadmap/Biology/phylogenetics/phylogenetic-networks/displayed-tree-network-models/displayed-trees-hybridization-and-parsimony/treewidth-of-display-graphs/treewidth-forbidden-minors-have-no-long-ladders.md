# Treewidth forbidden minors have no long ladders

The graphs of treewidth at most $k$ are described by their minimal forbidden minors. This page asks how long a ladder, a grid of two rows attached to the rest of the graph only at its four corners, such a minimal forbidden minor can contain.

**Definitions.** An undirected graph $G$ *contains a ladder of length $k$* if the $2 \times (k+1)$ grid graph is an induced subgraph of $G$ that is attached to the rest of $G$ only through its four corner vertices. A *minor* of a graph is a graph obtained from it by deleting vertices and edges and contracting edges. A *minimal forbidden minor* for a minor-closed class of graphs is a graph that is not in the class while all of its proper minors are in the class. A *tree decomposition* of $G$ is a tree whose nodes carry sets of vertices of $G$ (bags), such that every vertex lies in some bag, both ends of every edge lie together in some bag, and the bags that contain any one vertex form a connected subtree. Its width is the largest bag size minus one. The *treewidth* of $G$ is the least width of a tree decomposition of $G$. Here $k$ is any non-negative integer.

**Theorem.** For every integer $k \ge 0$, minimal forbidden minors for the class of graphs of treewidth at most $k$ contain no ladders of length greater than $4$.

## Sources

- Steven Chaplick, Steven Kelk, Ruben Meuwese, Matus Mihalak and Georgios Stamoulis, "Snakes and Ladders: A Treewidth Story", Lecture Notes in Computer Science (2023), 187–200, <https://doi.org/10.1007/978-3-031-43380-1_14>; numbering as in arXiv:2302.10662: Abstract and Section 1.
