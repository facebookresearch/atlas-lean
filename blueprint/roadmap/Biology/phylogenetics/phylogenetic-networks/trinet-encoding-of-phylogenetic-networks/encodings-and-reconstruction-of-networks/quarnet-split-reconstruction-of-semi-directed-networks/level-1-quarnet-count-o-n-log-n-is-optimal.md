# Level-1 quarnet count $O(n\log n)$ is optimal

This page is about how many quarnets an algorithm must query to reconstruct a binary semi-directed level-1 network on $n$ leaves. It asks whether any algorithm can use asymptotically fewer quarnets than the $O(n\log n)$ that the level-1 reconstruction algorithm uses.

**Setting.** A (binary) semi-directed phylogenetic network on leaf set $X$ is a partially directed graph with two properties. It is obtained from a binary directed phylogenetic network on $X$ by undirecting all non-reticulation edges and suppressing the root. It has no parallel edges, degree-2 vertices, 1-blobs or 2-blobs. Here an $m$-blob is a maximal subgraph without cut-edges that has $m$ incident edges.

A binary directed phylogenetic network is a rooted acyclic directed graph without parallel edges with these properties:

- its root has out-degree two;
- its vertices of out-degree zero are the leaves $X$ and have in-degree one;
- its other vertices have in-degree one and out-degree two, or in-degree two and out-degree one (reticulation vertices);
- it has no 1-blobs or 2-blobs, other than possibly a blob with no incoming and two outgoing edges.

Directed edges point into reticulation (hybridization) vertices. The network is *level-1* if every blob (2-edge-connected component) contains at most one reticulation, i.e. cycles are vertex-disjoint.

A *quarnet* is the semi-directed network induced on four leaves. It is obtained from the network in two steps:

1. Take the union of all up-down paths between the four leaves. An up-down path from one leaf to another first follows edges directed towards the first leaf and then edges directed towards the second leaf. Undirected edges count as bidirected.
2. Exhaustively suppress 2-blobs and degree-2 vertices, and identify parallel edges.

The terms in the statement mean the following:

- "Such networks" are the binary semi-directed level-1 networks on $n$ leaves.
- The *query count* of a reconstruction algorithm is the number of quarnets it queries from an oracle that returns the quarnet on any four leaves. The level-1 reconstruction uses $O(n\log n)$ quarnets.
- Each quarnet carries $O(1)$ bits because there are only finitely many possible level-1 quarnets on a given set of four leaves.
- *Asymptotically optimal* means that no algorithm that uses only quarnets to reconstruct every such network needs asymptotically fewer quarnets in the worst case.
- $2^{\Omega(n\log n)}$ means at least $2^{cn\log n}$ for some constant $c > 0$ and all large $n$.

**Proposition.** The $O(n\log n)$ query count is asymptotically optimal, since there are $2^{\Omega(n\log n)}$ such networks and each quarnet carries $O(1)$ bits.

## Depends on

- [Blobs and the reduced unrooted tree of blobs of a phylogenetic network](../../../../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)
- [Level-1 networks from $O(n\log n)$ quarnets](level-1-networks-from-o-n-log-n-quarnets.md)

## Proof depends on

None.

## Sources

- Martin Frohn, Niels Holtgrefe, Leo van Iersel, Mark Jones and Steven Kelk, "Reconstructing semi-directed level-1 networks using few quarnets", Journal of Computer and System Sciences 152 (2025), 103655, <https://doi.org/10.1016/j.jcss.2025.103655>; numbering as in arXiv:2409.06034: Proposition prop:lower_bound2 (Section 5).
