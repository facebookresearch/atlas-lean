# Quadratic inverse-accuracy space lower bound for frequency moments

For every fixed real $k \ge 0$ with $k \ne 1$, any single-pass randomized streaming algorithm that $(1 \pm \varepsilon)$-approximates the $k$-th support frequency moment $F_k = \sum_{f_i > 0} f_i^k$ with constant error requires $\Omega(\varepsilon^{-2})$ bits of space.

## Statement

For a stream over $\{1, \dots, n\}$ with item frequencies $f_1, \dots, f_n \in \mathbb{N}$ and any real $k \ge 0$, define the *support frequency moment*

$$
F_k = \sum_{i \in [n],\; f_i > 0} f_i^k,
$$

so $F_0 = |\{i \in [n] : f_i > 0\}|$ is the number of distinct elements and $F_k$ agrees with the standard power sum for all $k > 0$. Fix any real $k \ge 0$ with $k \ne 1$. There exist constants $c_k, \varepsilon_0 > 0$ such that for all $\varepsilon \in (0, \varepsilon_0]$ and universe sizes $n \ge c_k \varepsilon^{-2}$, every single-pass randomized streaming algorithm that outputs an estimate $\hat{F}_k$ satisfying

$$
\Pr\bigl[(1 - \varepsilon) F_k \le \hat{F}_k \le (1 + \varepsilon) F_k\bigr] \ge \frac{2}{3}
$$

on every stream over $\{1, \dots, n\}$ uses at least $\Omega(\varepsilon^{-2})$ bits of memory (and for $F_0$, $\Omega(\varepsilon^{-2} + \log n)$ bits when combined with the $\Omega(\log n)$ distinct-elements lower bound of Alon–Matias–Szegedy).

## Proof

Set $m = \lfloor c \varepsilon^{-2} \rfloor$ with $2m \le n$ for a sufficiently small constant $c > 0$. Given an instance $(x, y) \in \{0,1\}^m \times \{0,1\}^m$ of $\mathrm{GHD}_{m, \sqrt{m}}$, Alice inserts the $m$ distinct items $(i, x_i)$ for $i \in \{1, \dots, m\}$ into the stream and sends the $s$-bit streaming memory state to Bob; Bob inserts $(i, y_i)$ for $i \in \{1, \dots, m\}$ and queries $\hat{F}_k$. In the combined stream, $m - \Delta(x, y)$ elements have frequency $2$ and $2\Delta(x, y)$ elements have frequency $1$, so

$$
F_k = 2^k (m - \Delta(x, y)) + 2\Delta(x, y) = 2^k m + (2 - 2^k) \Delta(x, y).
$$

Since $k \ne 1$, the coefficient $2 - 2^k$ is nonzero; a gap of $2\sqrt{m}$ in $\Delta(x, y)$ creates a relative gap of $\Theta(1/\sqrt{m}) = \Theta(\varepsilon)$ in $F_k$. Hence a $(1 \pm \varepsilon)$-approximation solves $\mathrm{GHD}_{m, \sqrt{m}}$ in one pass, forcing

$$
s \ge R_{1/3}(\mathrm{GHD}_{m, \sqrt{m}}) = \Omega(m) = \Omega(\varepsilon^{-2}).
$$

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Proof depends on

- [Chakrabarti–Regev lower bound for Gap-Hamming Distance](gap-hamming-distance-communication-lower-bound.md)
- [One-way communication complexity](one-way-communication-complexity.md)
- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Background

- [Polynomial space for approximating $F_k$, $k \ge 6$](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/space-lower-bound-freq-moment.md): Polynomial space lower bound $\Omega(n^{1 - 5/k})$ for $F_k$ when $k \ge 6$.

## Sources

- D. P. Woodruff, "Optimal space lower bounds for all frequency moments", *Proceedings of the 15th Annual ACM–SIAM Symposium on Discrete Algorithms (SODA)*, pp. 167–175, 2004, Theorem 1, [https://dl.acm.org/doi/10.5555/982792.982817](https://dl.acm.org/doi/10.5555/982792.982817).
- N. Alon, Y. Matias, and M. Szegedy, "The space complexity of approximating the frequency moments", *Journal of Computer and System Sciences* 58(1):137–147, 1999, [https://doi.org/10.1006/jcss.1997.1545](https://doi.org/10.1006/jcss.1997.1545).
- A. Chakrabarti and O. Regev, "An optimal lower bound on the communication complexity of Gap-Hamming-Distance", *SIAM Journal on Computing* 41(5):1299–1317, 2012, Section 1.2, [https://doi.org/10.1137/120861072](https://doi.org/10.1137/120861072).
