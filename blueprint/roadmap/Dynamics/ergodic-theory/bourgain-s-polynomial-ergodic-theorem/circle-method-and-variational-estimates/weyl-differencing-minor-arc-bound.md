# Weyl differencing and minor-arc decay for polynomial multipliers

By iterated Weyl differencing, the normalized polynomial exponential sum $m_N^P(\theta)$ decays polynomially in $N$ whenever $\theta$ admits a reduced Diophantine approximation $a/q$ with denominator $N^\delta \le q \le N^{d - \delta}$.

Let $P(x) = \sum_{j=0}^d c_j x^j \in \mathbb{Z}[x]$ have degree $d \ge 2$ and leading coefficient $c_d \neq 0$, and let $m_N^P(\theta) = \frac{1}{N} \sum_{n=0}^{N-1} e^{2\pi i P(n) \theta}$.

Suppose $\theta \in \mathbb{R}$ admits a reduced rational approximation $a/q$ ($q \ge 1$, $\gcd(a, q) = 1$) satisfying $|c_d \theta - a/q| \le q^{-2}$. Then for every $\varepsilon > 0$ there exists a constant $C_{d, \varepsilon} > 0$ independent of $N, a, q, \theta$ such that for all integers $N \ge 1$,

$$|m_N^P(\theta)| \le C_{d, \varepsilon} N^\varepsilon \left( q^{-1} + N^{-1} + q N^{-d} \right)^{2^{1-d}}.$$

In particular, for any $\delta \in (0, 1/2)$ and any $0 < \sigma < \delta / 2^{d-1}$, if there exists a reduced rational $a/q$ ($\gcd(a, q) = 1$) satisfying $|c_d \theta - a/q| \le q^{-2}$ and $N^\delta \le q \le N^{d - \delta}$, then one obtains power-saving minor-arc decay

$$|m_N^P(\theta)| \le C_{d, \delta, \sigma}' N^{-\sigma}.$$

The proof applies Cauchy–Schwarz $d - 1$ times (Weyl differencing) to reduce the degree-$d$ phase to a linear geometric sum, followed by the divisor bound on integer representations.

## Depends on

- [Fourier multiplier of a discrete polynomial ergodic average](polynomial-ergodic-fourier-multiplier.md)

## Proof depends on

- [Fourier multiplier of a discrete polynomial ergodic average](polynomial-ergodic-fourier-multiplier.md)

## Sources

- R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge University Press (1997), Lemma 2.4, [DOI: 10.1017/cbo9780511470929](https://doi.org/10.1017/cbo9780511470929).
- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §3, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
