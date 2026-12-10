# SPR and TBR diameter lower bounds of a tier

How far apart can two unrooted phylogenetic networks of the same tier be under SPR or TBR moves, which cut off a part of a network and reattach it elsewhere? This page gives lower bounds on the SPR and TBR diameters of a tier in terms of its number of vertices and its tier.

**Setting.** An (unrooted, binary) **phylogenetic network** on a leaf set $X$ with $\ell = |X| \ge 3$ is a connected graph whose vertices have degree 1 or 3, the degree-1 vertices bijectively labelled by $X$. If $N$ has $n$ vertices, then $n = 2(\ell + i - 1)$ for an integer $i \ge 0$, the **tier** (reticulation number) of $N$: the number of edges that must be deleted to obtain a phylogenetic tree. Let $\mathcal N_i(X)$ be the set of tier-$i$ networks. For an edge $e=\{v,w\}$ with $v$ of degree $3$ whose other two neighbours $v_1,v_2$ are not adjacent, an *SPR* on $e$ deletes $e$, suppresses $v$, and joins $w$ by a new edge to a vertex subdividing an edge not incident to $w$, which must lie in the component not containing $w$ if $e$ is a cut-edge (an edge whose removal disconnects the graph). If in addition $w$ has degree $3$ and its other two neighbours $w_1,w_2$ are not adjacent, a *TBR* on $e$ deletes $e$, suppresses $v$ and $w$, and adds an edge between subdivision vertices of two edges $e_1,e_2$, which must lie in different components if $e$ is a cut-edge. SPR and TBR operations preserve the tier, and $\Delta_i^{\mathrm{SPR}}$, $\Delta_i^{\mathrm{TBR}}$ denote the diameters of $\mathcal N_i(X)$ under these operations: the largest, over all pairs of tier-$i$ networks, of the least number of such operations that turn one into the other. Here $\ln$ is the natural logarithm.

**Proposition.** For $i \ge 2$,
$$\Delta_i^{\mathrm{TBR}} \ge \frac12 \Delta_i^{\mathrm{SPR}} \ge \frac{(n-3)\ln(\frac n2 - 2) - (2i-1)\ln(i-1) - (n-2i)}{8 \ln 2\,(n+i)}.$$

The source states this bound for all $i \ge 1$, but at $i = 1$ the term $(2i-1)\ln(i-1)$ is undefined and the Stirling bound it uses for $(i-1)!$ needs $i - 1 \ge 1$. For $i = 1$ the same counting argument, with $(i-1)! = 1$, gives the bound with that term omitted.

## Expansion

The lower bound is a counting argument: at most $2(n+i-1)(n+i-4)$ networks are one SPR move from a given one, and comparing this with the number of networks in the tier, as in the NNI case, bounds the SPR diameter below. TBR and SPR distances agree up to a factor of two, because each TBR operation can be done by two SPR operations, so the same counting bounds the TBR diameter.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Bounds for phylogenetic network space metrics", arXiv:1702.05609 (2017), Proposition 7.1, <https://doi.org/10.48550/arXiv.1702.05609>. Published version: Journal of Mathematical Biology 76 (2017) 1229–1248, <https://doi.org/10.1007/s00285-017-1171-0>.
