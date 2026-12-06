# Weyl differencing and minor-arc decay for polynomial multipliers

By iterated Weyl differencing, the normalized polynomial exponential sum $m_N^P(\theta)$ is bounded in terms of a reduced Diophantine approximation $a/q$ of $c_d \theta$.

Let $P(x) = \sum_{j=0}^d c_j x^j \in \mathbb{Z}[x]$ have degree $d \ge 2$ and leading coefficient $c_d \neq 0$, and let $m_N^P(\theta) = \frac{1}{N} \sum_{n=0}^{N-1} e^{2\pi i P(n) \theta}$.

Suppose $\theta \in \mathbb{R}$ admits a reduced rational approximation $a/q$ ($q \ge 1$, $\gcd(a, q) = 1$) satisfying $|c_d \theta - a/q| \le q^{-2}$. Then for every $\varepsilon > 0$ there exists a constant $C_{d, \varepsilon} > 0$ independent of $N, a, q, \theta$ such that for all integers $N \ge 1$,

$$|m_N^P(\theta)| \le C_{d, \varepsilon} N^\varepsilon \left( q^{-1} + N^{-1} + q N^{-d} \right)^{2^{1-d}}.$$

The proof applies Cauchy–Schwarz $d - 1$ times (Weyl differencing) to reduce the degree-$d$ phase to a linear geometric sum, followed by the divisor bound on integer representations.

## Remarks

Derived from the displayed bound, and stated by neither cited source: for $\delta \in (0, 1/2)$ and $0 < \sigma < \delta / 2^{d-1}$, if $N^\delta \le q \le N^{d - \delta}$ then each of $q^{-1}$, $N^{-1}$ and $q N^{-d}$ is at most $N^{-\delta}$, and taking $\varepsilon = \delta 2^{1-d} - \sigma$ gives the power-saving decay $|m_N^P(\theta)| \le C'_{d, \delta, \sigma} N^{-\sigma}$.

## Depends on

- [Fourier multiplier of a discrete polynomial ergodic average](polynomial-ergodic-fourier-multiplier.md)

## Proof depends on

- [Fourier multiplier of a discrete polynomial ergodic average](polynomial-ergodic-fourier-multiplier.md)

## Sources

- R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge University Press (1997), Lemma 2.4, [DOI: 10.1017/cbo9780511470929](https://doi.org/10.1017/cbo9780511470929).
- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §3, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
