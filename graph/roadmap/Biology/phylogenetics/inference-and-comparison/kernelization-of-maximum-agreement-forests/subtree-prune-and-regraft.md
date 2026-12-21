# Subtree prune and regraft

Let $T$ be an [unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md) on a set $X$ of taxa. A **subtree prune and regraft** (SPR) on $T$ is carried out as follows.

1. Delete an edge $\{u, v\}$ of $T$. Let $t$ be the component containing $v$ (the pruned subtree) and $T - t$ the component containing $u$; either end of the edge may play the role of $v$.
2. Choose an edge $\{a, b\}$ of $T - t$; there is no such move when $T - t$ has no edge, that is, when $u$ is a leaf.
3. Subdivide $\{a, b\}$ by a new vertex $w$ (replace the edge by the edges $\{a, w\}$ and $\{w, b\}$) and add the edge $\{w, v\}$.
4. Apply a forced contraction at $u$, which now has degree two: delete $u$ and join its two neighbours by an edge.

A tree $T'$ on $X$ is *obtained from $T$ by one SPR* when $T'$ is [isomorphic](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md) to a tree produced from $T$ in this way.

## Depends on

- [Unrooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/unrooted-binary-tree.md)
- [Isomorphism of unrooted binary phylogenetic trees](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso.md)

## Proof depends on

None.

## Sources

- B. L. Allen and M. Steel, Subtree transfer operations and their induced metrics on evolutionary trees, Ann. Comb. 5 (2001), 1–15, Definitions 1.1 and 2.2 (pp. 2–3). <https://doi.org/10.1007/s00026-001-8006-8>; author's copy: <https://www.math.canterbury.ac.nz/~m.steel/Non_UC/files/research/rearrangement.pdf>
