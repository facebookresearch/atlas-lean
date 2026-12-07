# NNI diameter lower bound for a network tier

How far apart can two unrooted phylogenetic networks of the same tier be under nearest neighbour interchange (NNI) moves? This page gives a lower bound on the NNI diameter of a tier in terms of its number of vertices and its tier.

**Setting.** An (unrooted, binary) **phylogenetic network** on a leaf set $X$ with $\ell = |X| \ge 3$ is a connected graph whose vertices have degree 1 or 3, the degree-1 vertices bijectively labelled by $X$. If $N$ has $n$ vertices, then $n = 2(\ell + i - 1)$ for an integer $i \ge 0$, the **tier** (reticulation number) of $N$: the number of edges that must be deleted to obtain a phylogenetic tree. Let $\mathcal N_i(X)$ be the set of tier-$i$ networks. An *NNI* replaces a path $v_1,v_2,v_3,v_4$ in which neither $\{v_1,v_3\}$ nor $\{v_2,v_4\}$ is an edge by the path $v_1,v_3,v_2,v_4$. NNI operations preserve the tier. The NNI distance of two networks in $\mathcal N_i(X)$ is the least number of NNI operations that turn one into the other, and $\Delta_i$ denotes the diameter of $\mathcal N_i(X)$ under it, the largest such distance over all pairs of networks. Here $\log_6$ is the logarithm to base 6 and $e$ is the base of the natural logarithm.

**Theorem.** For $i \ge 2$,
$$\Delta_i \ge \frac{1}{20}\Big[(n-3)\log_6\Big(\frac n2 - 2\Big) - (2i-1)\log_6(i-1) - (n-2i)\log_6 e - 2n\Big].$$

The source states this bound for all $i \ge 1$, but at $i = 1$ the term $(2i-1)\log_6(i-1)$ is undefined and the Stirling bound it uses for $(i-1)!$ needs $i - 1 \ge 1$. For $i = 1$ the same counting argument, with $(i-1)! = 1$, gives the bound with that term omitted.

## Expansion

The lower bound is a counting argument: at most $6^{2(\ell+i-1)+10m}$ networks lie within $m$ NNI moves of a given one, while an explicit family of "echidna" networks built from a cycle with pendant leaves gives a lower bound on the number of networks in the tier. Comparing the two with Stirling's formula forces $m$ to be of order $n \log n$ when the tier is small compared with the number of leaves (for instance $i$ fixed). These bounds govern how far local search in network space may need to travel.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Bounds for phylogenetic network space metrics", arXiv:1702.05609 (2017), Theorem 4.3, <https://doi.org/10.48550/arXiv.1702.05609>. Published version: Journal of Mathematical Biology 76 (2017) 1229–1248, <https://doi.org/10.1007/s00285-017-1171-0>.
