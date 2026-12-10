# Tree-of-blobs from $O(n^3)$ quarnet-splits

This page is about the tree-of-blobs of a binary semi-directed phylogenetic network of any level. It asks how fast an algorithm can reconstruct this tree, and how many quarnet-splits it must query, when it has direct access to the quarnet-splits of the network.

**Setting.** A (binary) semi-directed phylogenetic network on leaf set $X$ is a partially directed graph with two properties. It is obtained from a binary directed phylogenetic network on $X$ by undirecting all non-reticulation edges and suppressing the root. It has no parallel edges, degree-2 vertices, 1-blobs or 2-blobs. Here an $m$-blob is a maximal subgraph without cut-edges that has $m$ incident edges.

A binary directed phylogenetic network is a rooted acyclic directed graph without parallel edges with these properties:

- its root has out-degree two;
- its vertices of out-degree zero are the leaves $X$ and have in-degree one;
- its other vertices have in-degree one and out-degree two, or in-degree two and out-degree one (reticulation vertices);
- it has no 1-blobs or 2-blobs, other than possibly a blob with no incoming and two outgoing edges.

Directed edges point into reticulation (hybridization) vertices. No bound is put on the number of reticulations in a blob. The network has $n = |X|$ leaves.

A bipartition $A \mid B$ of $X$ is a *split* of the network if it is induced by a cut-edge. This means that removing that cut-edge disconnects the leaves in $A$ from those in $B$. The *tree-of-blobs* of the network is the unique undirected phylogenetic tree that has the same splits as the network. Equivalently, it is the tree obtained when each blob is contracted to a single vertex.

A *quarnet* is the semi-directed network induced on four leaves. It is obtained from the network in two steps:

1. Take the union of all up-down paths between the four leaves. An up-down path from one leaf to another first follows edges directed towards the first leaf and then edges directed towards the second leaf. Undirected edges count as bidirected.
2. Exhaustively suppress 2-blobs and degree-2 vertices, and identify parallel edges.

A *quarnet-split* $a_1a_2 \mid b_1b_2$ records a split of the quarnet's tree-of-blobs on $\{a_1,a_2,b_1,b_2\}$.

The algorithm has direct access to an oracle. When it queries four leaves, the oracle tells whether their quarnet has a non-trivial split and, if so, which one. Using $m$ quarnet-splits means making $m$ such queries. Queries that show no non-trivial split also count.

**Theorem.** From quarnet-splits, the tree-of-blobs of any (binary) semi-directed network on $n$ leaves, as defined in the Setting, can be reconstructed in $O(n^3)$ time using $O(n^3)$ quarnet-splits.

## Depends on

- [Blobs and the reduced unrooted tree of blobs of a phylogenetic network](../../../../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)

## Proof depends on

- [Characterizing splits by quarnet-splits](characterizing-splits-by-quarnet-splits.md)

## Sources

- Martin Frohn, Niels Holtgrefe, Leo van Iersel, Mark Jones and Steven Kelk, "Reconstructing semi-directed level-1 networks using few quarnets", Journal of Computer and System Sciences 152 (2025), 103655, <https://doi.org/10.1016/j.jcss.2025.103655>; numbering as in arXiv:2409.06034: main tree-of-blobs theorem of Section 3 (stated in the abstract and the Discussion).
