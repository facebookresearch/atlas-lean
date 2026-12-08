# SPR distance at most twice TBR distance

This page compares the subtree prune and regraft (SPR) distance and the tree bisection and reconnection (TBR) distance between two unrooted phylogenetic networks in the same tier. It asks how much larger the SPR distance can be than the TBR distance.

Use the networks and tiers $N_i(X)$ of [the NNI diameter bounds](nni-diameter-bounds-for-network-tiers.md), with $n = 2(\ell + i - 1)$ vertices in tier $i$. A network on $X$ is a connected graph in which every vertex has degree 1 or 3 and whose leaves (the degree-1 vertices) are labelled by the elements of $X$, and $\ell = |X|$. Subtree prune and regraft (SPR) and tree bisection and reconnection (TBR) extend to networks by detaching an edge at one or both ends and reattaching it elsewhere, keeping the result a network in the same tier. An SPR move removes an edge $\{v, w\}$, suppresses $v$, and joins $w$ to a new vertex that subdivides an edge not adjacent to the removed edge. A TBR move removes the edge, suppresses both $v$ and $w$, and adds a new edge between subdivision vertices of two edges. For $N, N' \in N_i(X)$, $d_{\rm SPR}(N, N')$ and $d_{\rm TBR}(N, N')$ are the least numbers of SPR moves, respectively TBR moves, that transform $N$ into $N'$. Every SPR move is a TBR move, so $d_{\rm TBR} \le d_{\rm SPR}$ ([NNI, SPR and TBR move inclusions in network tiers](nni-spr-and-tbr-move-inclusions-in-network-tiers.md)).

**Theorem.** For the comparison in the other direction, conversely $d_{\rm SPR}(N,N') \le 2\,d_{\rm TBR}(N,N')$ for $N, N' \in N_i(X)$.

## Depends on

- [NNI diameter bounds for tiers of phylogenetic networks](nni-diameter-bounds-for-network-tiers.md)
- [NNI, SPR and TBR move inclusions in network tiers](nni-spr-and-tbr-move-inclusions-in-network-tiers.md)

## Proof depends on

None.

## Expansion

Every TBR move can be simulated by at most two SPR moves, which gives the factor 2.

## Sources

- A. Francis, K. T. Huber, V. Moulton, T. Wu, "Bounds for phylogenetic network space metrics", Journal of Mathematical Biology (2018), Lemma 8, <https://doi.org/10.1007/s00285-017-1171-0>, PMCID PMC5829221.
