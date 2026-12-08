# Hardy–Littlewood major-arc approximation for polynomial multipliers

Near a rational frequency $a/q$ with small denominator $q$, the polynomial ergodic multiplier $m_N^P(\theta)$ factors into a complete exponential sum $S_P(a/q)$ times a continuous oscillatory integral $v_N^P(\theta - a/q)$.

Let $P \in \mathbb{Z}[x]$ have degree $d \ge 2$ and positive leading coefficient $c_d$, and let $a/q \in \mathbb{Q}$ with $q \ge 1$ and $\gcd(a, q) = 1$. Define the normalized complete exponential sum and continuous oscillatory integral by

$$S_P(a/q) = \frac{1}{q} \sum_{r=0}^{q-1} e^{2\pi i P(r) a / q}, \qquad v_N^P(\beta) = \int_0^1 e^{2\pi i \beta P(N t)}\,dt.$$

1. **Major-arc asymptotic:** For every integer $N \ge 1$ and real $\beta = \theta - a/q$, splitting $n = m q + r$ and applying Euler–Maclaurin summation gives

$$\left| m_N^P(a/q + \beta) - S_P(a/q) v_N^P(\beta) \right| \le C_P \frac{q}{N} \left(1 + |\beta| N^d\right)$$

for a constant $C_P > 0$ depending only on $P$.

2. **Complete-sum and integral decay:** By Hua's complete exponential-sum estimate, $|S_P(a/q)| \le C_{P, \varepsilon} q^{-1/d + \varepsilon}$ for every $\varepsilon > 0$, while Van der Corput's lemma gives $|v_N^P(\beta)| \le C_P' (1 + |\beta| N^d)^{-1/d}$.

Together with minor-arc decay, this replaces $m_N^P(\theta)$ on dyadic scales $N = 2^k$ by a sum of smooth multi-frequency localizations centered at rational points $a/q$ of small denominator.

## Depends on

- [Fourier multiplier of a discrete polynomial ergodic average](polynomial-ergodic-fourier-multiplier.md)

## Proof depends on

- [Fourier multiplier of a discrete polynomial ergodic average](polynomial-ergodic-fourier-multiplier.md)

## Sources

- R. C. Vaughan, *The Hardy–Littlewood Method*, 2nd ed., Cambridge University Press (1997), Ch. 2 and Theorem 7.1, [DOI: 10.1017/cbo9780511470929](https://doi.org/10.1017/cbo9780511470929).
- J. Bourgain, *Pointwise ergodic theorems for arithmetic sets*, Publ. Math. IHÉS 69 (1989), 5–41, §3–4, [DOI: 10.1007/bf02698838](https://doi.org/10.1007/bf02698838).
