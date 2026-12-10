# NNI diameter upper bound for a network tier

How far apart can two unrooted phylogenetic networks of the same tier be under nearest neighbour interchange (NNI) moves? This page gives an upper bound on the NNI diameter of a tier $i \ge 1$ in terms of its number of vertices and its tier.

**Setting.** An (unrooted, binary) **phylogenetic network** on a leaf set $X$ with $\ell = |X| \ge 3$ is a connected graph whose vertices have degree 1 or 3, the degree-1 vertices bijectively labelled by $X$. If $N$ has $n$ vertices, then $n = 2(\ell + i - 1)$ for an integer $i \ge 0$, the **tier** (reticulation number) of $N$: the number of edges that must be deleted to obtain a phylogenetic tree. Let $\mathcal N_i(X)$ be the set of tier-$i$ networks. An *NNI* replaces a path $v_1,v_2,v_3,v_4$ in which neither $\{v_1,v_3\}$ nor $\{v_2,v_4\}$ is an edge by the path $v_1,v_3,v_2,v_4$. NNI operations preserve the tier. The NNI distance of two networks in $\mathcal N_i(X)$ is the least number of NNI operations that turn one into the other, and $\Delta_i$ denotes the diameter of $\mathcal N_i(X)$ under it, the largest such distance over all pairs of networks. For an integer $m$, $\binom{m}{2} = m(m-1)/2$.

**Theorem.** For $i \ge 1$, $\Delta_i \le 3n + \binom{n/2 + i - 1}{2} - 2$.

## Expansion

The upper bound is constructive. A network is simple when all its cut-edges are incident to a leaf, and pseudo-Hamiltonian when some cycle passes through every non-leaf vertex. At most $\ell + i - 3$ NNI moves remove all non-trivial cut-edges and make the network simple, at most $n$ more make it pseudo-Hamiltonian, and two pseudo-Hamiltonian networks differ by at most $\binom{n/2+i-1}{2}$ moves, as in sorting by adjacent transpositions. These bounds govern how far local search in network space may need to travel.

## Sources

- Andrew Francis, Katharina T. Huber, Vincent Moulton and Taoyang Wu, "Bounds for phylogenetic network space metrics", arXiv:1702.05609 (2017), Theorem 5.6, <https://doi.org/10.48550/arXiv.1702.05609>. Published version: Journal of Mathematical Biology 76 (2017) 1229–1248, <https://doi.org/10.1007/s00285-017-1171-0>.
