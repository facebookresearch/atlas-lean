# 4-leaf chain reduction keeps display treewidth

Two phylogenetic trees on the same taxa are often made smaller with the subtree and common chain reductions. This page asks to how few leaves common chains can be truncated while the treewidth of the display graph of the two trees stays the same.

**Definitions.** An *unrooted binary phylogenetic tree* on a taxon set $X$ is an undirected connected tree whose internal vertices have degree 3 and whose leaves are labelled bijectively by $X$. $|X|$ is the number of taxa. Two such trees are equal, $T_1 = T_2$, if a label-preserving isomorphism maps one onto the other. For two unrooted binary phylogenetic trees $T_1, T_2$ on the same taxon set $X$, the *display graph* $D(T_1,T_2)$ is obtained from the disjoint union of the trees by identifying leaves with the same label. A *common chain* is a sequence of taxa $x_1,\dots,x_k$ whose pendant leaves hang in the same order along a path in both trees. The *common chain reduction* truncates such a chain to a bounded number of taxa. The *subtree reduction* replaces a common pendant subtree by a single leaf. Both preserve the tree dissimilarities for which they were introduced. A *tree decomposition* of a graph $G$ is a tree whose nodes carry sets of vertices of $G$ (bags), such that every vertex lies in some bag, both ends of every edge lie together in some bag, and the bags that contain any one vertex form a connected subtree. Its width is the largest bag size minus one. The *treewidth* $\mathrm{tw}(G)$ is the least width of a tree decomposition of $G$.

**Theorem.** Let $T_1 \neq T_2$ be unrooted binary phylogenetic trees on $X$ with $|X| \ge 4$. Exhaustive application of the subtree reduction and of the common chain reduction with chains truncated to $4$ leaves does not change $\mathrm{tw}(D(T_1,T_2))$. Truncating common chains to $3$ leaves can decrease the treewidth, so $4$ is optimal.

## Expansion

A common chain of $k$ taxa produces a ladder with $k-1$ squares in the display graph. A taxon that sits on opposite sides of the chain in the two trees supplies the extra cycle that plays the role of the buffer square, so the result on ladders in general graphs transfers to display graphs.

## Sources

- Steven Chaplick, Steven Kelk, Ruben Meuwese, Matus Mihalak and Georgios Stamoulis, "Snakes and Ladders: A Treewidth Story", Lecture Notes in Computer Science (2023), 187–200, <https://doi.org/10.1007/978-3-031-43380-1_14>; numbering as in arXiv:2302.10662: Theorem 4.
