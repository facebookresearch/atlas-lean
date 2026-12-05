# Kosambi's map function is non-decreasing and concave with limit one half

[Kosambi's map function](kosambi.md) $r_K(d) = \frac12\tanh(2d)$, $d \ge 0$, satisfies

$$r_K(0) = 0, \qquad r_K'(d) \ge 0 \ \text{for all } d \ge 0, \qquad r_K'(0) = 1,$$

$$r_K''(d) \le 0 \ \text{for all } d \ge 0, \qquad \lim_{d \to \infty} r_K(d) = \tfrac12,$$

the derivatives at $d = 0$ being taken from the right.

## Depends on

- [Kosambi's map function](kosambi.md)

## Remarks

These are Zhao and Speed's condition (A), (A1)–(A5), for a function defined on $[0, \infty)$ (p. 1371). Writing
Kosambi's map function as $M_K$, they give $M_K'(d) = 4(e^{2d} + e^{-2d})^{-2}$ and
$M_K''(d) = -16(e^{2d} - e^{-2d})/(e^{2d} + e^{-2d})^3$, and state that (A) is satisfied (p. 1372). Their
Theorem 1 states that for a function $M$ from $[0, \infty)$ into $[0, \frac12]$ satisfying (A) there is a
stationary renewal chiasma process whose map function is $M$ and whose renewal density is $-M''$ (p. 1371); for
Kosambi's map function they give the interevent density
$16(e^{2d} - e^{-2d})/(e^{2d} + e^{-2d})^3$ of that process (p. 1372).

## Expansion

The following are derived here, not stated in the sources.

- For $d \ge 0$, $0 \le r_K(d) < \frac12$, since $0 \le \tanh(2d) < 1$.
- $r_K'(d) = \operatorname{sech}^2(2d) = 4(e^{2d} + e^{-2d})^{-2} > 0$, and
  $r_K''(d) = -4\operatorname{sech}^2(2d)\tanh(2d)$, which vanishes at $d = 0$.
- As $d \to 0^+$, $\tanh y = y - y^3/3 + O(y^5)$ gives $r_K(d) = d - \frac43d^3 + O(d^5)$, so
  $(r_K(d) - d)/d^3 \to -\frac43$, while [Haldane's map function](haldane.md) $r_H(d) = (1 - e^{-2d})/2$ satisfies
  $r_H(d) = d - d^2 + O(d^3)$, so $(r_H(d) - d)/d^2 \to -1$. The two agree to first order; at second order Haldane's
  has the term $-d^2$ and Kosambi's none.

## Sources

- H. Zhao and T. P. Speed, "On genetic map functions", *Genetics* 142 (1996), 1369–1377,
  <https://doi.org/10.1093/genetics/142.4.1369>: p. 1371, condition (A) and Theorem 1; p. 1372, the Kosambi map
  function, its first and second derivatives, condition (A), and the interevent density.
