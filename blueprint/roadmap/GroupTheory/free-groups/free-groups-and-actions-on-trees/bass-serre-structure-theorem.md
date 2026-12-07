# Bass–Serre theory: groups acting on trees without inversions

This node covers the structure theory of a group $G$ acting by graph automorphisms on a non-empty tree $T$ (a connected undirected simple graph without cycles) **without inversions**, that is, no element maps an edge to itself with its endpoints exchanged. Roughly, such a $G$ decomposes into the stabilizers of vertices and edges of $T$, glued along the combinatorics of the quotient graph $G\backslash T$; the decomposition is the fundamental group of a graph of groups. The simplest cases are an amalgamated free product of two vertex stabilizers over an edge stabilizer, when $G\backslash T$ is a single edge, and an HNN extension, when $G\backslash T$ is a single loop. Free products, amalgamated free products and HNN extensions are characterized by actions on trees with such orbit structures and stabilizers.

## Depends on

- [Amalgamated free product (pushout of groups)](../free-products/amalgamated-free-product.md)
- [HNN extension of a group](../free-products/hnn-extension.md)
- [Free product of monoids and groups](../free-products/free-product.md)
- [Action of a monoid or a group on a set](../../permutation-groups/group-actions/group-action.md)
- [Stabilizer of a point under a group action](../../permutation-groups/group-actions/stabilizer-group-action.md)
- [Orbit of a point under a group action](../../permutation-groups/group-actions/orbit.md)

## Proof depends on

The prerequisites to separate are described under Expansion.

## Expansion

Following Serre's *Trees* (the reference Löh gives), once its statements are checked against that edition: separate the definitions of a graph of groups, of its fundamental group and of its Bass–Serre tree; the segment case (an amalgamated free product acts without inversions on a tree with a segment as quotient, and conversely); the loop case for HNN extensions; and the general structure theorem, with vertex lifts forming a lift of a maximal tree of $G\backslash T$ and each remaining edge lifted with its origin in that lift, so that the edge-to-vertex monomorphisms are determined. The free-action case is [A group is free if and only if it acts freely on a tree](free-groups-are-the-groups-acting-freely-on-trees.md).

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Outlook 1.3.11 and Outlook 3.2.6, which refer to Jean-Pierre Serre, *Trees*, corrected second printing of the 1980 English translation, Springer Monographs in Mathematics, Springer, 2003, and to Ross Geoghegan, *Topological methods in group theory*, Graduate Texts in Mathematics 243, Springer, 2008.
- Lawk Mineh, *Geometric group theory*, Lecture 14 (January 2026), [lecture notes](https://lawk-mineh.github.io/files/course/Lecture_14.pdf), Section 1: Definition 1.9 (the quotient graph of groups of an action on a tree without edge inversions, with the stabilizers of vertices and edges as vertex and edge groups) and Theorem 1.10 (the group is the fundamental group of that graph of groups, and the tree is its Bass–Serre tree); Examples 1.3 and 1.4 (on a single edge with distinct endpoints the fundamental group is an amalgamated free product, on a single loop an HNN extension); Definition 1.8 (the Bass–Serre tree of a graph of groups, whose vertex and edge stabilizers are the conjugates of the vertex and edge groups and whose quotient is the underlying graph); and the proof of Theorem 1.14 (a free product as the fundamental group of a single-edge graph of groups with trivial edge group).
- Trees as in Mathlib's [`SimpleGraph.IsTree`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Combinatorics/SimpleGraph/Acyclic.lean#L56 "SimpleGraph.IsTree"): a simple graph that is connected, which includes being non-empty, and has no cycles; this matches Löh, Definitions 2.1.1, 2.1.6 and 2.1.8.
