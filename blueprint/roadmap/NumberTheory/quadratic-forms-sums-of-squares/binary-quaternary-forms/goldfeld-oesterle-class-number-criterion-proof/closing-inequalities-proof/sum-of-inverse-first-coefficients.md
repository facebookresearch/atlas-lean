# The sum of the inverse first coefficients

Let $-d$ be a fundamental discriminant with $d > 4$, $h = h(-d)$, $Q_d^{\mathrm{réd}}$ and $a(q)$ be as in
[$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md), and let $U$ be
[Oesterlé's parameter](../split-primes-below-parameter.md), $V = (d/4)^{1/h}$ and $P(d)$ the set of primes dividing $d$ other than the largest one.

**Lemma.** $1 \le \sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1} \le \alpha_1 \prod_{p \in P(d)} (1 + 1/p)$ with
$\alpha_1 = (1 + h/U)(1 + V^{-1})/(1 - V^{-1})$ (Oesterlé's (3.5.1)).

## Proof

The principal form has $a(q) = 1$, which gives the lower bound. The number of $q$ with $a(q) = n$ is at most the
coefficient $\nu_n$ of (1.3.2). The $q$ for which $a(q)$ has a prime factor $\ge U$ number at most $h$ and have $a(q) \ge U$,
contributing at most $h/U$ times the rest; the others have $a(q)$ composed of the primes below $U$, which by
[the split primes below $U$](../split-primes-below-parameter.md) are, besides inert primes, which do not occur, the ramified primes,
each to the first power and all in $P(d)$, as [the largest prime divisor of $d$ is at least $U$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-u-le-sup-prime-factors.md),
and at most one split prime $p_0$, to any power, with $p_0 \ge V$ by [a split prime is at least $(|D|/4)^{1/h}$](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/nat-abs-div-four-rpow-inv-gauss-class-nu.md). Summing $\nu_n/n$ over these $n$ gives
at most $\prod_{p \in P(d)} (1 + 1/p) \cdot (1 + V^{-1})/(1 - V^{-1})$.

## Depends on

- [$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md), for $Q_d^{\mathrm{réd}}$, $a(q)$ and (1.3.2)
- [Split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md), for $U$

## Proof depends on

- [Split primes below Oesterlé's parameter $U$](../split-primes-below-parameter.md)
- [The largest prime divisor of `d` is at least `U`](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-u-le-sup-prime-factors.md), for the ramified primes below $U$ lying in $P(d)$
- [A split prime is at least `(|D|/4)^{1/h}`](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/nat-abs-div-four-rpow-inv-gauss-class-nu.md), for $p_0 \ge V$
- [The reduced forms of a fundamental discriminant number $h$](../reduced-forms-fundamental-discriminant-card.md)

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.5.1).
