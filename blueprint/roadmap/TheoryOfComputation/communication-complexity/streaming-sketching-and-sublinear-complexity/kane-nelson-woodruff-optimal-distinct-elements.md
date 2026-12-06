# Kane–Nelson–Woodruff optimal distinct-elements streaming algorithm

For $n \ge 2$ and $\varepsilon \in (0, 1/2]$, there is a one-pass streaming algorithm that $(1 \pm \varepsilon)$-approximates $F_0$ with probability at least $2/3$ using $O(\varepsilon^{-2} + \log n)$ bits, matching the space lower bound up to constant factors.

## Statement

Let $n \ge 2$ and $\varepsilon \in (0, 1/2]$. There exists a single-pass randomized streaming algorithm that, on every stream over $\{1, \dots, n\}$ with $F_0$ distinct elements, outputs $\hat{F}_0$ satisfying

$$
\Pr\bigl[(1 - \varepsilon) F_0 \le \hat{F}_0 \le (1 + \varepsilon) F_0\bigr] \ge \frac{2}{3}
$$

using $O(\varepsilon^{-2} + \log n)$ bits of space and $O(1)$ worst-case update time. Together with the $\Omega(\varepsilon^{-2} + \log n)$ lower bound, this determines the asymptotic space complexity of distinct-elements estimation.

## Expansion

Break the Kane–Nelson–Woodruff construction into four modular components:

1. *Rough estimator*: run a $O(\log n)$-bit constant-factor estimator to track $\log_2 F_0$ within an additive constant.
2. *Balls-into-bins variance analysis under $k$-wise independence*: hash items into $K = \Theta(\varepsilon^{-2})$ buckets using $O(1)$-wise independent hashing and analyze the number of nonempty buckets at the rough-estimator sampling level.
3. *Variable-length offset encoding*: store per-bucket trailing-zero counts relative to a shared base level using $O(1)$ amortized bits per bucket via a prefix-free variable-length array, removing the $\log\log n$ factor from BJKST.
4. *De-amortization*: maintain $O(1)$ worst-case update time without losing the $O(\varepsilon^{-2} + \log n)$ space bound.

## Depends on

- [Randomized streaming algorithm with $s$ bits of memory](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/streaming-algorithm.md)
- [Frequency moment of a stream](../../../ComputerScience/randomized-algorithms/frequency-moments-of-data-streams/freq-moment.md)

## Proof depends on

- [BJKST hash-compressed $(1 \pm \varepsilon)$-approximation for distinct elements](bjkst-distinct-elements-space-bound.md)
- [Constant-factor estimation of the number of distinct elements](../../../ComputerScience/randomized-algorithms/streaming-and-memory-hierarchy-models/constant-factor-estimation-of-the-number-of.md)

## Background

- [Quadratic inverse-accuracy space lower bound for frequency moments](frequency-moment-eps-dependence-lower-bound.md): Matching $\Omega(\varepsilon^{-2} + \log n)$ space lower bound.

## Sources

- D. M. Kane, J. Nelson, and D. P. Woodruff, "An optimal algorithm for the distinct elements problem", *Proceedings of the 29th ACM SIGMOD–SIGACT–SIGART Symposium on Principles of Database Systems (PODS)*, pp. 41–52, 2010, Theorem 1, [https://doi.org/10.1145/1807085.1807094](https://doi.org/10.1145/1807085.1807094).
