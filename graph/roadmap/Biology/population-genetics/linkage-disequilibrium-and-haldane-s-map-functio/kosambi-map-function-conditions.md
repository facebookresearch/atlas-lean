# Kosambi's map function is non-decreasing and concave with limit one half

[Kosambi's map function](kosambi.md) $r_K(d) = \frac12\tanh(2d)$, a function of a real number $d$, is differentiable, and so is its derivative $r_K'$, and

$$r_K(0) = 0, \qquad r_K'(d) \ge 0 \ \text{for every real } d, \qquad r_K'(0) = 1,$$

$$r_K''(d) \le 0 \ \text{for every } d \ge 0, \qquad \lim_{d \to \infty} r_K(d) = \tfrac12.$$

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

## Sources

- H. Zhao and T. P. Speed, "On genetic map functions", *Genetics* 142 (1996), 1369–1377,
  <https://doi.org/10.1093/genetics/142.4.1369>: p. 1371, condition (A) and Theorem 1; p. 1372, the Kosambi map
  function, its first and second derivatives, condition (A), and the interevent density.
