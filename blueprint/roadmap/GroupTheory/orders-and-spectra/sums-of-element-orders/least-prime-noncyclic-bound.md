# Sharp noncyclic bound in terms of the least prime divisor

Let $G$ be a finite noncyclic group of order $n$, and let $q$ be the least prime divisor of $n$. Then

$$
\psi(G)\leq
\frac{(q^3-q+1)(q+1)}{q^5+1}\,\psi(C_n).
$$

Equality holds if and only if there is a positive integer $m$ such that $n=q^2m$, $\gcd(m,q!)=1$, and

$$
G\cong(C_q\times C_q)\times C_m.
$$

The least-prime hypothesis matters: $\gcd(m,q!)=1$ excludes all prime divisors at most $q$, not merely $q$ itself.

## Depends on

- [Sum of element orders](sum-of-element-orders.md)
- [Cyclic subgroups](../../group-basics/cyclic-subgroup.md)

## Proof depends on

- [Coprime multiplicativity](direct-product-equality.md)
- [Cyclic prime-power formula](cyclic-prime-power-formula.md)
- [Normal cyclic Sylow bound](normal-cyclic-sylow-bound.md)

## Expansion

Separate the large-element reduction, the induction through normal cyclic Sylow subgroups, the remaining noncyclic prime-power cases, and the equality classification from the cited proof. Also isolate the elementary fact that the displayed rational function decreases for real q at least 2, used by the seven-elevenths corollary.

## Sources

- M. Herzog, P. Longobardi and M. Maj, *An exact upper bound for sums of element orders in non-cyclic finite groups*, Journal of Pure and Applied Algebra **222** (2018), 1628–1642.
- M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), Theorem B.
