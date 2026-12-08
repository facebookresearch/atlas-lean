# NNI, SPR and TBR move inclusions in network tiers

This page compares three kinds of rearrangement moves on unrooted phylogenetic networks within one tier: nearest neighbour interchange (NNI), subtree prune and regraft (SPR) and tree bisection and reconnection (TBR). It asks how the sets of these moves, and the distances that they define, relate to each other.

Use the networks and tiers $N_i(X)$ of [the NNI diameter bounds](nni-diameter-bounds-for-network-tiers.md), with $n = 2(\ell + i - 1)$ vertices in tier $i$. A network on $X$ is a connected graph in which every vertex has degree 1 or 3 and whose leaves (the degree-1 vertices) are labelled by the elements of $X$, and $\ell = |X|$. An NNI move replaces a path $v_1, v_2, v_3, v_4$, in which neither $\{v_1, v_3\}$ nor $\{v_2, v_4\}$ is an edge, by the path $v_1, v_3, v_2, v_4$. Subtree prune and regraft (SPR) and tree bisection and reconnection (TBR) extend to networks by detaching an edge at one or both ends and reattaching it elsewhere, keeping the result a network in the same tier. An SPR move removes an edge $\{v, w\}$, suppresses $v$, and joins $w$ to a new vertex that subdivides an edge not adjacent to the removed edge. A TBR move removes the edge, suppresses both $v$ and $w$, and adds a new edge between subdivision vertices of two edges. When the removed edge is a cut-edge, the new attachment lies in the component not containing $w$ (SPR), or the two attachments lie in distinct components (TBR). For $\Theta \in \{\mathrm{NNI}, \mathrm{SPR}, \mathrm{TBR}\}$ and $N, N' \in N_i(X)$, $d_\Theta(N, N')$ is the least number of $\Theta$ moves that transform $N$ into $N'$. These define metrics $d_{\rm NNI}$, $d_{\rm SPR}$, $d_{\rm TBR}$ within a tier.

**Theorem.** (Inclusions) $\mathrm{NNI} \subseteq \mathrm{SPR} \subseteq \mathrm{TBR}$ as sets of moves, so $d_{\rm TBR} \le d_{\rm SPR} \le d_{\rm NNI}$.

## Depends on

- [NNI diameter bounds for tiers of phylogenetic networks](nni-diameter-bounds-for-network-tiers.md)

## Proof depends on

None.

## Sources

- A. Francis, K. T. Huber, V. Moulton, T. Wu, "Bounds for phylogenetic network space metrics", Journal of Mathematical Biology (2018), Lemma 7, <https://doi.org/10.1007/s00285-017-1171-0>, PMCID PMC5829221.
