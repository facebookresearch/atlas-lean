# The upper bound for $J(U^*)$

Let $-d$ be a fundamental discriminant with $d > 4$, $h = h(-d)$, $Q_d^{\mathrm{réd}}$ and $a(q)$ be as in
[$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md), and let $U$ be
[Oesterlé's parameter](../split-primes-below-parameter.md), $V = (d/4)^{1/h}$ and $P(d)$ the set of primes dividing $d$ other than the largest one. Let $c_4, c_5, c_6$ and $J(U^*)$ be as in [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md).

**Lemma.** For every real $\alpha_1$ with $\sum_{q \in Q_d^{\mathrm{réd}}} a(q)^{-1} \le \alpha_1 \prod_{p \in P(d)} (1 + 1/p)$,

$$|J(U^*)| \le c_5 \alpha_5 h \prod_{p \in P(d)} (1 + 1/p), \qquad \alpha_5 = \alpha_1 + \frac{c_4}{c_5} \frac{h}{\sqrt U}\Bigl(\Bigl|\log \frac{dM}{U}\Bigr| + 3\Bigr)^4 + \frac{c_6}{c_5} \frac{h}{\sqrt d}.$$

With the $\alpha_1$ of [the sum of the inverse first coefficients](sum-of-inverse-first-coefficients.md), this is Oesterlé's (3.5.5).

## Proof

Insert the bound on $\sum_q a(q)^{-1}$ into the bound for $J(U^*)$, and use $\prod_{p \in P(d)} (1 + 1/p) \ge 1$ for the last two terms.

## Depends on

- [Oesterlé's bound for $J(U^*)$](../bound-for-j-u-star.md), for $c_4$, $c_5$, $c_6$ and $J(U^*)$
- [$\zeta_K(s)/\zeta(2s)$ as a sum over reduced forms](../zeta-over-zeta-double-reduced-forms.md), for $Q_d^{\mathrm{réd}}$ and $a(q)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.5.5) and $\alpha_5$.
