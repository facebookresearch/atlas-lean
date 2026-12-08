# Lower bound on SPR and TBR tier diameters

This page concerns how far apart two unrooted phylogenetic networks in the same tier can be under subtree prune and regraft (SPR) and tree bisection and reconnection (TBR) moves. It gives a lower bound on the SPR and TBR diameters of a tier that has at least one reticulation.

Use the networks and tiers $N_i(X)$ of [the NNI diameter bounds](nni-diameter-bounds-for-network-tiers.md), with $n = 2(\ell + i - 1)$ vertices in tier $i$. A network on $X$ is a connected graph in which every vertex has degree 1 or 3 and whose leaves (the degree-1 vertices) are labelled by the elements of $X$, and $\ell = |X|$. Subtree prune and regraft (SPR) and tree bisection and reconnection (TBR) extend to networks by detaching an edge at one or both ends and reattaching it elsewhere, keeping the result a network in the same tier. For $N, N' \in N_i(X)$, $d_{\rm SPR}(N, N')$ and $d_{\rm TBR}(N, N')$ are the least numbers of SPR moves, respectively TBR moves, that transform $N$ into $N'$. Each tier is connected under SPR and under TBR, and these define metrics $d_{\rm SPR}$, $d_{\rm TBR}$ within a tier, with diameters $\Delta_i^{\rm SPR}$, $\Delta_i^{\rm TBR}$: the largest value of $d_{\rm SPR}$, respectively $d_{\rm TBR}$, over all pairs of networks in $N_i(X)$. Here $\ln$ is the natural logarithm.

**Theorem.** 2. (Lower bound) For $i \ge 1$ and $n \ge 6$,

$$\Delta_i^{\rm TBR} \ge \tfrac12\Delta_i^{\rm SPR} \ge \frac{(n-3)\ln(n/2 - 2) - (2i-1)\ln(i-1) - (n-2i)}{8\ln\big(2(n+i)\big)},$$

with the convention $\ln 0 = 0$.

For tier 0 (trees) linear-order bounds on $\Delta_0^{\rm TBR} \le \Delta_0^{\rm SPR}$ were known before; the result above concerns $i \ge 1$.

## Depends on

- [NNI diameter bounds for tiers of phylogenetic networks](nni-diameter-bounds-for-network-tiers.md)

## Proof depends on

- [NNI diameter bounds for tiers of phylogenetic networks](nni-diameter-bounds-for-network-tiers.md)
- [SPR distance at most twice TBR distance](spr-distance-at-most-twice-tbr-distance.md)

## Expansion

Every TBR move can be simulated by at most two SPR moves, which gives the factor 2. The lower bound repeats the counting argument of the NNI case: the number of networks within $m$ SPR moves of a fixed one is bounded by counting, for each move, the choices of edge to detach and of attachment points, a polynomial in $n + i$ per move, while $|N_i(X)| \ge (\ell + i - 3)!/(i-1)!$.

## Sources

- A. Francis, K. T. Huber, V. Moulton, T. Wu, "Bounds for phylogenetic network space metrics", Journal of Mathematical Biology (2018), Proposition 4, <https://doi.org/10.1007/s00285-017-1171-0>, PMCID PMC5829221.
