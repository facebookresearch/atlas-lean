# Cache-oblivious search complexity of the van Emde Boas layout

A root-to-leaf search in a static complete binary search tree stored in the Bender–Demaine–Farach-Colton van Emde Boas layout incurs at most $4 \log_{L+1} N + \log_{L+1} 2 = O(\log_L N)$ cache misses in the ideal-cache model for every block size $L \ge 2$, without knowing $L$.

Let $T$ be a static complete binary search tree of $N = 2^h - 1$ keys ($h \ge 1$, one tree node per memory word) stored in the power-of-two [recursive van Emde Boas tree layout](van-emde-boas-tree-layout.md), and consider the [ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md) with cache line size $L \ge 2$ words and cache size $Z \ge 2L$ words.

**Theorem (Bender, Demaine, and Farach-Colton, Section 2.1, Lemma 2.2; Prokop, Section 10.2).** Any root-to-leaf search in $T$ incurs at most

$$
Q_{\mathrm{search}}(N; L) \le 4 \log_{L + 1} N + \log_{L + 1} 2 = O(\log_L N)
$$

cache misses (specifically at most $2$ cache lines per level-of-detail subtree), independent of $Z$ and $L$.

## Proof sketch

Choose the unique *level of detail* in the power-of-two recursive splitting where every full bottom subtree $S$ at that level has height $h_S = 2^k$ satisfying $2^{h_S} - 1 \le L < 2^{2 h_S} - 1$ (equivalently, $\frac{1}{2}\log_2(L + 1) < h_S \le \log_2(L + 1)$). Each such subtree $S$ contains $|S| = 2^{h_S} - 1 \le L$ nodes stored contiguously in memory, so loading $S$ touches at most $2$ cache lines of size $L$ (at most $2$ cache misses). Because every subtree along the root-to-leaf path has height $h_S$ (except possibly the single topmost subtree of height $\le h_S$), a root-to-leaf path of length $h = \log_2(N + 1)$ visits at most

$$
\left\lceil \frac{h}{h_S} \right\rceil \le \left\lceil \frac{2 \log_2(N + 1)}{\log_2(L + 1)} \right\rceil
$$

subtrees. Each subtree incurs at most $2$ cache misses, giving at most $4 \log_{L+1}(N + 1) + 2 = O(\log_L N)$ misses directly; Bender, Demaine, and Farach-Colton's sharper counting in Lemma 2.2 tightens the additive constant to $4 \log_{L+1} N + \log_{L+1} 2$.

## Depends on

- [Recursive van Emde Boas tree layout](van-emde-boas-tree-layout.md)
- [The ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md)

## Proof depends on

- [Recursive van Emde Boas tree layout](van-emde-boas-tree-layout.md)
- [The ideal-cache model](../cache-oblivious-algorithms/the-ideal-cache-model.md)

## Sources

- M. A. Bender, E. D. Demaine and M. Farach-Colton, "Cache-Oblivious B-Trees", *SIAM Journal on Computing* 35(2):341–358, 2005, [doi:10.1137/S0097539701389956](https://doi.org/10.1137/S0097539701389956), Section 2.1, Lemma 2.2.
- H. Prokop, *Cache-Oblivious Algorithms*, Master's thesis, Massachusetts Institute of Technology, 1999, [https://dspace.mit.edu/entities/publication/504b13f7-fc01-41d2-8537-269b0267d51f](https://dspace.mit.edu/entities/publication/504b13f7-fc01-41d2-8537-269b0267d51f), Section 10.2.
