# Level-1 networks from $O(n\log n)$ quarnets

This page is about binary semi-directed level-1 networks. It asks how fast an algorithm with direct access to the network's quarnets, quarnet-splits or displayed quartets can reconstruct the network. It also asks how many of these 4-leaf objects the algorithm must use, either for the full network or up to the placement of reticulations in small cycles.

**Setting.** A (binary) semi-directed phylogenetic network on leaf set $X$ is a partially directed graph with two properties. It is obtained from a binary directed phylogenetic network on $X$ by undirecting all non-reticulation edges and suppressing the root. It has no parallel edges, degree-2 vertices, 1-blobs or 2-blobs. Here an $m$-blob is a maximal subgraph without cut-edges that has $m$ incident edges.

A binary directed phylogenetic network is a rooted acyclic directed graph without parallel edges with these properties:

- its root has out-degree two;
- its vertices of out-degree zero are the leaves $X$ and have in-degree one;
- its other vertices have in-degree one and out-degree two, or in-degree two and out-degree one (reticulation vertices);
- it has no 1-blobs or 2-blobs, other than possibly a blob with no incoming and two outgoing edges.

Directed edges point into reticulation (hybridization) vertices. The network has $n = |X|$ leaves.

The network is *level-1* if every blob (2-edge-connected component) contains at most one reticulation, i.e. cycles are vertex-disjoint. So every blob is a single vertex or a $k$-cycle. A $k$-cycle is a cycle of $k \ge 3$ vertices, with directions disregarded. A 3-cycle is a *triangle*.

A *quarnet* is the semi-directed network induced on four leaves. It is obtained from the network in two steps:

1. Take the union of all up-down paths between the four leaves. An up-down path from one leaf to another first follows edges directed towards the first leaf and then edges directed towards the second leaf. Undirected edges count as bidirected.
2. Exhaustively suppress 2-blobs and degree-2 vertices, and identify parallel edges.

The objects that the algorithms use are these:

- A *quarnet-split* $a_1a_2 \mid b_1b_2$ records a split of the quarnet's tree-of-blobs. A split is a bipartition of the leaves induced by a cut-edge.
- A *four-cycle quarnet* is a quarnet whose only internal blob is a 4-cycle, with each of its four leaves attached to that cycle.
- The *displayed quartets* of the network are the unrooted binary 4-leaf trees that its quarnets display. A tree is displayed by a semi-directed network if it can be obtained from the network in four steps: delete one reticulation edge per reticulation vertex, undirect the remaining reticulation edges, remove all vertices that are not on a path between two leaves, and suppress degree-2 vertices.

The algorithms have direct access to an oracle that returns the requested object on any four leaves. Using $m$ objects means making $m$ queries.

The two weaker forms of reconstruction mean the following:

- *Up to placing reticulations* in triangles (or 4-cycles) means that the output does not determine which vertex of such a cycle is the reticulation.
- *Up to collapsing triangles* means that a triangle of the network may be returned as a single vertex.

**Theorem.** For a binary semi-directed level-1 network on $n \ge 4$ leaves:

- (a) from its quarnets, the network can be reconstructed in $O(n^2)$ time using only $O(n\log n)$ quarnets;
- (b) from quarnet-splits and four-cycle quarnets, it can be reconstructed up to placing reticulations in triangles and collapsing triangles, in $O(n^2)$ time with $O(n\log n)$ quarnet-splits and $O(n)$ four-cycle quarnets;
- (c) from displayed quartets, it can be reconstructed up to placing reticulations in triangles and 4-cycles and collapsing triangles, in $O(n^2)$ time with $O(n\log n)$ quartets.

## Depends on

- [Blobs and the reduced unrooted tree of blobs of a phylogenetic network](../../../../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)

## Proof depends on

- [Characterizing splits by quarnet-splits](characterizing-splits-by-quarnet-splits.md)

## Expansion

Leaves are inserted one at a time into a growing canonical form. To place a new leaf $x$, the algorithm walks a balanced decomposition of the current network. At each cut-edge $uv$ with split $A \mid B$, a constant number of quarnet-splits $a_1x \mid b_1b_2$ decides on which side $x$ belongs. These quarnet-splits use $a_1$, $b_1$ and a distinguishing set of the blob that contains $v$. So each insertion costs $O(\log n)$ queries, in the spirit of binary search for trees. Within a cycle, four-cycle quarnets locate the attachment point and the reticulation. Quarnets are the natural input because they are identifiable from sequence data under standard network models, whereas the full network is not inferred directly.

## Sources

- Martin Frohn, Niels Holtgrefe, Leo van Iersel, Mark Jones and Steven Kelk, "Reconstructing semi-directed level-1 networks using few quarnets", Journal of Computer and System Sciences 152 (2025), 103655, <https://doi.org/10.1016/j.jcss.2025.103655>; numbering as in arXiv:2409.06034: Theorem thm:level1_construction, parts (a)-(c) (Section 5).
