# Quarnet test for cut-edge splits

This page asks how to decide, using only the four-leaf subnetworks (quarnets) of a semi-directed binary phylogenetic network, whether a given split of its leaf set comes from a cut-edge of the network. The question is posed for networks of any level.

**Setting.** A *semi-directed (binary) phylogenetic network* $N$ on a finite leaf set $X$ is the mixed graph obtained from a rooted binary phylogenetic network by undirecting every arc except those entering reticulations (vertices of indegree $2$) and suppressing the root; it has no parallel arcs, no degree-2 vertices, and no blob (maximal 2-edge-connected subgraph with at least three vertices) with at most two incident edges/arcs. The network is *level-$k$* if each of its blobs contains at most $k$ reticulations; the result below holds for every $k$. For $A\subseteq X$, $|A|\ge2$, the **restriction** $N|_A$ keeps the vertices lying on a **∧-path** between two leaves of $A$ (a sequence of distinct vertices $(v_1,\dots,v_p)$ such that, for some $i$, both $(v_i,\dots,v_1)$ and $(v_i,\dots,v_p)$ are semi-directed paths) and then applies, repeatedly and while any applies, the *suppression operations*: (BLS) collapse a blob with at most two incident edges/arcs, other than two arcs leaving it, to a single vertex, deleting it if it has degree $1$; (PAS) for two parallel arcs $(u,v)$ with $u, v$ of degree $3$, remove both arcs, reattach every other arc or edge at $v$ to $u$, and delete $v$; and, for a degree-$2$ vertex $v$, (V1) replace edges $\{u,v\},\{v,w\}$ by an edge $\{u,w\}$, (V2) replace an edge $\{u,v\}$ and an arc $(v,w)$ by an arc $(u,w)$, or (V3) replace arcs $(u,v),(v,w)$ by an arc $(u,w)$, deleting $v$. The result does not depend on the order of the operations, and $N|_A$ is again a semi-directed phylogenetic network. A **quarnet** is a semi-directed phylogenetic network with four leaves. A *split* $A|B$ of $X$ is a partition of $X$ into two non-empty sets $A$ and $B$. A *cut-edge* of $N$ is an edge whose deletion disconnects $N$. A split $A|B$ of $X$ is a **cut-edge split** (CE-split) of $N$ if deleting some cut-edge of $N$ leaves two components with leaf sets $A$ and $B$; it is *trivial* if $|A|=1$ or $|B|=1$, and *non-trivial* otherwise. In the statement below, $a_1$ and $a_2$ denote two distinct leaves in $A$, and $b_1$ and $b_2$ denote two distinct leaves in $B$; then $N|_{\{a_1,a_2,b_1,b_2\}}$ is the restriction of $N$ to these four leaves, which is a quarnet, and $\{a_1,a_2\}\,|\,\{b_1,b_2\}$ is a split of its leaf set $\{a_1,a_2,b_1,b_2\}$.

**Theorem.** Let $N$ be a semi-directed binary phylogenetic network on $X$ (of any level) and $A|B$ a split of $X$. Then $A|B$ is a CE-split of $N$ if and only if either $A|B$ is trivial ($|A|=1$ or $|B|=1$), or $A|B$ is non-trivial and for all pairwise distinct $a_1,a_2\in A$, $b_1,b_2\in B$,

$$\{a_1,a_2\}\,|\,\{b_1,b_2\}\ \text{ is a CE-split of } N|_{\{a_1,a_2,b_1,b_2\}} .$$

## Depends on

- [Blobs and the reduced unrooted tree of blobs of a phylogenetic network](../../../../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)

## Proof depends on

None.

## Expansion

The "only if" direction holds because restriction preserves a cut-edge separating $a_1,a_2$ from $b_1,b_2$. The main work is the converse when $N$ is simple: then every non-trivial split fails to be a CE-split, and one must exhibit $a_1,a_2\in A$, $b_1,b_2\in B$ whose quarnet keeps a blob separating neither pair. This is done on a rooting of $N$, using that in a simple network every non-root, non-leaf vertex has an arc entering its descendant set from outside, and that every arc lies on one of two arc-disjoint directed paths ending at a leaf-reticulation; these paths survive restriction to suitably chosen leaves. The general case reduces to the simple one by restricting to a blob. The result places no restriction on the level.

## Sources

- Katharina T. Huber, Leo van Iersel, Mark Jones, Vincent Moulton and Leonie Veenema - Nipius, "When are Quarnets Sufficient to Reconstruct Semi-directed Phylogenetic Networks?", Bulletin of Mathematical Biology 87 (2025), 136, <https://doi.org/10.1007/s11538-025-01510-5>; numbering as in arXiv:2408.12997: Section 5, Theorem 5.1.
