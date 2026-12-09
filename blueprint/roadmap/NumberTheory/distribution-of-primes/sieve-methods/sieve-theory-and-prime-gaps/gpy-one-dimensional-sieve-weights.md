# Goldston–Pintz–Yıldırım one-dimensional Selberg sieve weights

For an admissible $k$-tuple $\mathcal{H} = \{h_1, \dots, h_k\}$, truncation level $R \ge 2$, and smooth shift parameter $\ell \in \mathbb{Z}_{\ge 0}$, the GPY one-dimensional sieve weights approximate the Selberg $\Lambda^2$-sieve detector of products $\prod_{i=1}^k (n + h_i)$ with few prime factors.

Let $\mathcal{H} = \{h_1, \dots, h_k\} \subset \mathbb{Z}$ be an admissible finite set of $k \ge 2$ distinct integers, let $R \ge 2$ be a real truncation level, and let $\ell \in \mathbb{Z}_{\ge 0}$ be an integer smoothing parameter. For every integer $n \in \mathbb{Z}$, write $P_{\mathcal{H}}(n) := \prod_{i=1}^k (n + h_i)$, and define the Goldston–Pintz–Yıldırım (GPY) one-dimensional Selberg sieve divisor weights for $d \in \mathbb{Z}_{\ge 1}$ by

$$
\lambda_d := \begin{cases} \dfrac{\mu(d)}{(k + \ell)!} \left(\log \dfrac{R}{d}\right)^{k + \ell} & \text{if } d \le R, \\ 0 & \text{if } d > R, \end{cases}
$$

and the corresponding nonnegative GPY detection weights by

$$
\Lambda_R(n; \mathcal{H}, \ell) := \sum_{d \mid P_{\mathcal{H}}(n)} \lambda_d,
\qquad
w_n := \bigl(\Lambda_R(n; \mathcal{H}, \ell)\bigr)^2 \ge 0.
$$

Increasing the exponent from $k$ (the classical Selberg weight for detecting $k$-tuples of primes simultaneously) to $k + \ell$ softens the sieve to detect integers $n$ for which $P_{\mathcal{H}}(n)$ has at most $k + \ell$ prime factors, which lets the GPY ratio exceed the two-prime detection threshold whenever the level of distribution $\theta$ of primes in arithmetic progressions satisfies $\theta > \tfrac{1}{2}$ (and reach the critical threshold $\theta = \tfrac{1}{2}$ for arbitrarily small relative gaps $o(\log p_n)$).

## Depends on

- [Admissible finite sets of integers](../../prime-patterns/hardy-littlewood-prime-tuples-conjecture/is-admissible-finset.md)
- [Möbius function](../../../arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-function.md)

## Proof depends on

None.

## Sources

- D. A. Goldston, J. Pintz, and C. Y. Yıldırım, *Primes in tuples I*, [Ann. of Math. (2) 170 (2009), no. 2, 819–862](https://doi.org/10.4007/annals.2009.170.819), Section 2, equations (2.1)–(2.5).
