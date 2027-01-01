# Consecutive-window MFE folding in expected O(NL) time

Let $s = s_0 \cdots s_{N-1}$ be an RNA sequence. In the [nearest-neighbour minimum free energy (MFE) recursions](../zuker-s-minimum-free-energy-algorithm/zuker-mfe.md), $V(i,j)$, for $0 \le i \le j < N$, is the cost of $s_i \cdots s_j$ as one block of the exterior loop: $V(i,i) = 0$ for a single unpaired base, and for $i < j$ the MFE over structures in which $s_i$ pairs with $s_j$ (a **closed structure**), or $+\infty$ if they cannot pair. Then

$$W(i, j) = \min\Big\{ V(i, j),\ \min_{i \le k < j} \big( W(i, k) + W(k+1, j) \big) \Big\}$$

is [the main folding recursion](mfe.md), the MFE of $s_i \cdots s_j$; internal-loop sizes are bounded by a constant, so the $W$ recursion is the cubic bottleneck. The **consecutive windows folding problem** asks, for a window length $1 \le L < N$, for $W(i, i + L - 1)$ for every window start $0 \le i \le N - L$.

**[Triangle inequality](mfe-le-add.md) and candidates.** $W(i, j') \le W(i, j) + W(j+1, j')$ for $i \le j < j'$. Hence [every optimal split can be taken with one block as its left part](mfe-eq-min-split-min.md), $W(i,j) = \min\{ V(i,j), \min_{i \le k < j} V(i,k) + W(k+1, j)\}$, and if $V(i,j) \ge V(i,k) + W(k+1, j)$ for some $k < j$, then [$V(i, j) + W(j+1, j') \ge V(i,k) + W(k+1, j')$ for every $j' > j$](add-mfe-le-of-le.md). Call $j$ a [**candidate**](is-candidate.md) in row $i$ if $V(i,j) < V(i,k) + W(k+1,j)$ for all $i \le k < j$; [only candidates need be considered as split points](mfe-eq-min-candidates.md):

$$W(i, j) = \min\Big\{ V(i,j),\ \min_{k \text{ candidate},\ k < j} V(i,k) + W(k+1, j) \Big\}.$$

**Theorem 3 of the source** states that computing the $L$-wide band of $W$ in decreasing row order and increasing column order, with the candidate list of row $i$ restarted at each row, where each entry is first set to the provisional value $\min_{k \text{ in the list}} V(i,k) + W(k+1,j)$ over the candidates $k < j$ found so far ($+\infty$ for an empty list) and $j$ is appended to the list, with $W(i,j) \leftarrow V(i,j)$, whenever $V(i,j)$ is smaller than that provisional value, solves the consecutive windows folding problem in $O(N + L^2)$ space and, once the table $V$ is supplied and under the hypothesis of the running-time item below, in $O(NL)$ expected time. The paragraph after its proof adds an $O(L)$ trace-back. These pages state the corresponding results:

- [Correctness of the band](band-eq-mfe.md) and [the algorithm solves the consecutive windows folding problem](window-energy-eq-mfe.md): filling the band this way gives $W(i,j)$ at every band entry $i \le j < \min(i+L, N)$, hence $W(i, i+L-1)$ at every window start $i$ with $i + L \le N$, for $L \ge 1$. With the table of [blocks of the exterior loop](zuker-block.md), energy $0$ for a single unpaired base and Zuker's closed-structure energy otherwise, [the algorithm computes the minimum free energy of every window](window-energy-zuker-block-eq-inf.md), each window folded on its own with the loop energies read from its first position.
- [Expected running time $O(NL)$](lintegral-band-cost-le.md), [with a constant independent of $N$ and $L$](lintegral-band-cost-le-tsum.md): if, for a random table $V$, the optimal folding of $s_i \cdots s_j$ is closed with probability at most $b\,(j-i)^{-c}$ for all $i < j$, with $b \ge 0$ and $c > 1$, then the expected operation count of filling the band (computing $V$ itself not counted) is at most $NL\,(2 + b\sum_{q \ge 1} q^{-c})$.
- [Locality](row-scan-congr.md): row $i$ reads the table of later rows only at entries $(i', j)$ with $i < i' \le j < i + \min(L, N-i)$, within the $L - 1$ rows below it. From this the source concludes that only an $L \times L$ block must be kept, hence its $O(N + L^2)$ space bound. The page states this locality, not a count of memory cells.
- [Trace-back in $O(L)$ steps](traceback-spec.md): following [the trace-back labels](split-label.md) from $(i,j)$ gives at most $j+1-i$ blocks that tile $[i,j]$ and whose energies $V$ add up to $W(i,j)$. A block is a single unpaired base or a closed structure; the structure inside a closed block, which comes from the recursion of $V$, is not traced.

This improves the naive $O(N L^3)$ (fold each window independently) and the $O(N L^2)$ band algorithm.

## Sources

- Y. Horesh, Y. Wexler, I. Lebenthal, M. Ziv-Ukelson and R. Unger, "RNAslider: a faster engine for consecutive windows folding and its application to the analysis of genomic folding asymmetry", BMC Bioinformatics 10 (2009) 76, Eqs. (1)–(4), (2a), (3a), Definitions 1–3, Lemma 1, Theorems 1–3, <https://doi.org/10.1186/1471-2105-10-76>, PMCID PMC2682796.
