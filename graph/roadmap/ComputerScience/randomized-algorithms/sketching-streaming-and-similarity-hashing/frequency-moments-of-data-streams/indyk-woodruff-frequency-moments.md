# Indyk–Woodruff theorem: $\tilde{O}(n^{1 - 2/k})$-space streaming approximation of frequency moments $F_k$

For every $k > 2$, the $k$-th frequency moment $F_k$ of an insertion-only data stream over a universe of size $n$ can be $(1 \pm \varepsilon)$-approximated in a single pass using $\tilde{O}(n^{1 - 2/k})$ bits of space, matching the $\Omega(n^{1 - 2/k})$ one-pass lower bound of Chakrabarti, Khot, and Sun (2003) up to polylogarithmic factors.

**Theorem (Indyk and Woodruff, 2005).** Let $k > 2$ be a fixed real constant and let $\varepsilon \in (0, 1)$. Consider an insertion-only one-pass data stream of length $m = \mathrm{poly}(n)$ updating a nonnegative frequency vector $f \in \mathbb{N}^n$ with $k$-th frequency moment $F_k = \sum_{i=1}^n f_i^k$. There exists a one-pass randomized streaming algorithm that outputs an estimate $\tilde{F}_k$ satisfying

$$
(1 - \varepsilon) F_k \le \tilde{F}_k \le (1 + \varepsilon) F_k
$$

with probability at least $2/3$, using space

$$
O\!\left(n^{1 - 2/k} \cdot \mathrm{poly}\!\left(\varepsilon^{-1}, \log n\right)\right)
$$

bits.

## Depends on

- [Frequency moment of a stream](freq-moment.md)
- [Randomized streaming algorithm with $s$ bits of memory](streaming-algorithm.md)

## Proof depends on

- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Add a planned prerequisite page for the Count-Sketch / $\ell_2$ heavy-hitters streaming structure (finding all items $i$ with $f_i^2 \ge \phi F_2$ in $O(\phi^{-1} \log n)$ space using pairwise-independent hashing). Formalize the Indyk–Woodruff recursive subsampling reduction from $F_k$-estimation to $\ell_2$ heavy hitters: (1) bucket frequencies geometrically into $O(\log n)$ weight classes $W_j = \{i : \gamma^j \le f_i < \gamma^{j+1}\}$ so $F_k \approx \sum_j |W_j| \gamma^{j k}$; (2) across $O(\log n)$ subsampling levels $r = 0, 1, \dots, \lceil \log_2 n \rceil$ and independent repetitions per level, sample *separate* limited-independence hash functions per level and repetition (retaining each item at level $r$ with probability $2^{-r}$, rather than reusing a single nested stream across independent repetitions; Indyk and Woodruff, STOC 2005, Fk-Approximator steps 1–2 and §3.4); and (3) for each contributing class $W_j$, observe that at the level $r$ where $2^{-r} |W_j| = \Theta(1)$ its surviving elements become $\ell_2$ heavy hitters (threshold $\phi = \Omega(n^{-(1 - 2/k)} / \mathrm{polylog}(n))$), so running one-pass Count-Sketch / heavy-hitter frequency estimators on each subsampled stream identifies the surviving heavy items and estimates their frequencies in one pass to estimate $|W_j|$ in total space $\tilde{O}(n^{1 - 2/k} \mathrm{poly}(\varepsilon^{-1}))$.

## Background

- [Universal hash family](../../../data-structures/hashing/universal-hashing/is-universal.md): gives a pairwise collision bound; Indyk–Woodruff's Count-Sketch and level subsampling require pairwise/limited-independence hash families.

## Sources

- P. Indyk and D. Woodruff, "Optimal approximations of the frequency moments of data streams", *Proceedings of the 37th Annual ACM Symposium on Theory of Computing (STOC 2005)*, 202–208, Section 3 (§3.4).
- A. Chakrabarti, S. Khot, and X. Sun, "Near-optimal lower bounds on the multi-party communication complexity of set disjointness", *Proceedings of the 18th IEEE Annual Conference on Computational Complexity (CCC 2003)*, 107–117, Theorem 2.7 (via Theorem 2.6 and Section 4).
