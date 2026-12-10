# Characterizing splits by quarnet-splits

This page is about binary semi-directed phylogenetic networks. It asks how the splits of such a network relate to the splits of its 4-leaf subnetworks (quarnets). The answer gives a test of whether a given bipartition of the leaves is a split of the network.

**Setting.** A (binary) semi-directed phylogenetic network on leaf set $X$ is a partially directed graph with two properties. It is obtained from a binary directed phylogenetic network on $X$ by undirecting all non-reticulation edges and suppressing the root. It has no parallel edges, degree-2 vertices, 1-blobs or 2-blobs. Here an $m$-blob is a maximal subgraph without cut-edges that has $m$ incident edges.

A binary directed phylogenetic network is a rooted acyclic directed graph without parallel edges with these properties:

- its root has out-degree two;
- its vertices of out-degree zero are the leaves $X$ and have in-degree one;
- its other vertices have in-degree one and out-degree two, or in-degree two and out-degree one (reticulation vertices);
- it has no 1-blobs or 2-blobs, other than possibly a blob with no incoming and two outgoing edges.

Directed edges point into reticulation (hybridization) vertices. Let "the network" be such a semi-directed network on $X$.

A bipartition $A \mid B$ of $X$, with $A$ and $B$ non-empty, is a *split* of the network if it is induced by a cut-edge. This means that removing that cut-edge disconnects the leaves in $A$ from those in $B$. The partition $A \mid B$ is *non-trivial* if $|A| \ge 2$ and $|B| \ge 2$.

A *quarnet* is the semi-directed network induced on four leaves. It is obtained from the network in two steps:

1. Take the union of all up-down paths between the four leaves. An up-down path from one leaf to another first follows edges directed towards the first leaf and then edges directed towards the second leaf. Undirected edges count as bidirected.
2. Exhaustively suppress 2-blobs and degree-2 vertices, and identify parallel edges.

For four different leaves $a_1, a_2, b_1, b_2$ of $X$, $a_1a_2 \mid b_1b_2$ is a *quarnet-split* of the network if $\{a_1,a_2\} \mid \{b_1,b_2\}$ is a split of the quarnet on $\{a_1,a_2,b_1,b_2\}$, that is, it is induced by a cut-edge of that quarnet. Equivalently, it is a split of the quarnet's tree-of-blobs, the unique undirected phylogenetic tree with the same splits as the quarnet.

**Lemma.** For a non-trivial partition $A \mid B$ of $X$ and any $a_1 \in A$, $b_1 \in B$: $A \mid B$ is a split of the network iff $a_1a_2 \mid b_1b_2$ is a quarnet-split for all $a_2 \in A \setminus \{a_1\}$, $b_2 \in B \setminus \{b_1\}$.

## Depends on

- [Blobs and the reduced unrooted tree of blobs of a phylogenetic network](../../../../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)

## Proof depends on

None.

## Sources

- Martin Frohn, Niels Holtgrefe, Leo van Iersel, Mark Jones and Steven Kelk, "Reconstructing semi-directed level-1 networks using few quarnets", Journal of Computer and System Sciences 152 (2025), 103655, <https://doi.org/10.1016/j.jcss.2025.103655>; numbering as in arXiv:2409.06034: Lemma lem:splits (Section 3).
