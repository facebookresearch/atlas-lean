# Blob-tree encoding by quarnets

This page asks whether the blob tree of a semi-directed phylogenetic network, the tree that records its coarse tree-like structure, is determined by the four-leaf subnetworks (quarnets) that the network induces, with no bound on the level of the network.

**Setting.** A *semi-directed (binary) phylogenetic network* $N$ on a finite leaf set $X$ is the mixed graph obtained from a rooted binary phylogenetic network by undirecting every arc except those entering reticulations and suppressing the root; it has no parallel arcs, no degree-2 vertices, and no blob (maximal 2-edge-connected subgraph with at least three vertices) with at most two incident edges/arcs. For $A\subseteq X$, $|A|\ge2$, the **restriction** $N|_A$ keeps the vertices lying on a **∧-path** between two leaves of $A$ (a sequence of distinct vertices $(v_1,\dots,v_p)$ such that, for some $i$, both $(v_i,\dots,v_1)$ and $(v_i,\dots,v_p)$ are semi-directed paths) and then applies, repeatedly and while any applies, the *suppression operations*: (BLS) collapse a blob with at most two incident edges/arcs, other than two arcs leaving it, to a single vertex, deleting it if it has degree $1$; (PAS) for two parallel arcs $(u,v)$ with $u, v$ of degree $3$, remove both arcs, reattach every other arc or edge at $v$ to $u$, and delete $v$; and, for a degree-$2$ vertex $v$, (V1) replace edges $\{u,v\},\{v,w\}$ by an edge $\{u,w\}$, (V2) replace an edge $\{u,v\}$ and an arc $(v,w)$ by an arc $(u,w)$, or (V3) replace arcs $(u,v),(v,w)$ by an arc $(u,w)$, deleting $v$. The result does not depend on the order of the operations, and $N|_A$ is again a semi-directed phylogenetic network. A **quarnet** is a semi-directed phylogenetic network with four leaves, and $Q(N)=\{N|_A: A\subseteq X,\ |A|=4\}$. Here $N'$ denotes a second semi-directed phylogenetic network on the same leaf set $X$. $N$ and $N'$ have *the same set of quarnets (up to isomorphism)* if, for every $A\subseteq X$ with $|A|=4$, the quarnets $N|_A$ and $N'|_A$ are isomorphic by an isomorphism that fixes each leaf. The **blob tree** $B(N)$ is the unrooted tree obtained by contracting every blob of $N$ to a single vertex, and $B(N)\cong B(N')$ means that the two blob trees are isomorphic by an isomorphism that fixes each leaf in $X$.

**Theorem.** If $N$ and $N'$ are semi-directed phylogenetic networks on $X$ with the same set of quarnets (up to isomorphism), then $B(N)\cong B(N')$.

## Depends on

- [Blobs and the reduced unrooted tree of blobs of a phylogenetic network](../../../../../coalescent-theory/multispecies-coalescent/tree-of-blobs-identifiability/blob-and-tree-of-blobs-of-a-phylogenetic-network.md)

## Proof depends on

- [Quarnet test for cut-edge splits](quarnet-test-for-cut-edge-splits.md)

## Expansion

The CE-splits of $N$ are exactly the splits of its blob tree, and an unrooted phylogenetic tree is determined by its splits, so this result follows from the quarnet test for cut-edge splits. The result places no restriction on the level, which is why the coarse tree-like structure of a network is identifiable from four-taxon information even when the full network is not; it underlies consistency proofs for quarnet-based network reconstruction.

## Sources

- Katharina T. Huber, Leo van Iersel, Mark Jones, Vincent Moulton and Leonie Veenema - Nipius, "When are Quarnets Sufficient to Reconstruct Semi-directed Phylogenetic Networks?", Bulletin of Mathematical Biology 87 (2025), 136, <https://doi.org/10.1007/s11538-025-01510-5>; numbering as in arXiv:2408.12997: Section 5, Corollary 5.6.
