# Consecutive-window MFE folding in expected O(NL) time

Let $s = s_1 \cdots s_N$ be an RNA sequence. In the nearest-neighbour minimum free energy (MFE) recursions, $V(i,j)$ is the MFE of $s_i \cdots s_j$ over structures in which $s_i$ pairs with $s_j$ (a **closed structure**; $V = +\infty$ if they cannot pair), and

$$W(i, j) = \min\Big\{ V(i, j),\ \min_{i \le k < j} \big( W(i, k) + W(k+1, j) \big) \Big\}$$

is the [MFE](mfe.md) of $s_i \cdots s_j$; internal-loop sizes are bounded by a constant, so the $W$ recursion is the cubic bottleneck. The **consecutive windows folding problem** asks, for a window length $L < N$, for $W(i, i + L - 1)$ for every window start $i$.

**[Triangle inequality](mfe-le-add.md) and candidates.** $W(i, j') \le W(i, j) + W(j+1, j')$ for $i \le j < j'$. Hence every optimal split can be taken with a closed left part, $W(i,j) = \min\{ V(i,j), \min_{i \le k < j} V(i,k) + W(k+1, j)\}$, and if $V(i,j) \ge V(i,k) + W(k+1, j)$ for some $k < j$, then $V(i, j) + W(j+1, j') \ge V(i,k) + W(k+1, j')$ for every $j' > j$. Call $j$ a [**candidate**](is-candidate.md) in row $i$ if $V(i,j) < V(i,k) + W(k+1,j)$ for all $i \le k < j$; [only candidates need be considered as split points](mfe-eq-min-candidates.md):

$$W(i, j) = \min\Big\{ V(i,j),\ \min_{k \text{ candidate},\ k < j} V(i,k) + W(k+1, j) \Big\}.$$

**Theorem 3 of the source** bundles the following facts about computing the $L$-wide band of $W$ in decreasing row order and increasing column order, with the candidate list of row $i$ restarted at each row, where each entry is first set to the provisional value $\min_{k \text{ in the list}} V(i,k) + W(k+1,j)$ over the candidates $k < j$ found so far ($+\infty$ for an empty list) and $j$ is appended to the list, with $W(i,j) \leftarrow V(i,j)$, whenever $V(i,j)$ is smaller than that provisional value (that is, whenever $j$ is a candidate). Each fact is already proved, on its own page:

- [Correctness of the band](band-eq-mfe.md) and [the algorithm solves the consecutive windows folding problem](window-energy-eq-mfe.md): filling the band this way gives $W(i,j)$ at every band entry $i \le j < \min(i+L, N)$, hence $W(i, i+L-1)$ at every window start $i$ with $i + L \le N$.
- [Expected running time $O(NL)$](lintegral-band-cost-le.md), [with a constant independent of $N$ and $L$](lintegral-band-cost-le-tsum.md): under the polymer-folding assumption that the optimal folding of a segment of length $q$ is closed with probability $b\,q^{-c}$ for some $c > 1$, the expected operation count is at most $NL\,(2 + b\sum_{q \ge 1} q^{-c})$.
- [Locality](row-scan-congr.md): row $i$ reads the table of later rows only among the $L - 1$ rows below it, so only an $L \times L$ block of the band needs to be kept at once — the $O(N + L^2)$ space bound.
- [Trace-back in $O(L)$ steps](traceback-spec.md): a traceback of any window costs $O(L)$ additional time.

This improves the naive $O(N L^3)$ (fold each window independently) and the $O(N L^2)$ band algorithm.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009) 76, Eqs. (1)–(4), (2a), (3a), Definitions 1–3, Lemma 1, Theorems 1–3, <https://doi.org/10.1186/1471-2105-10-76>, PMCID PMC2682796.
