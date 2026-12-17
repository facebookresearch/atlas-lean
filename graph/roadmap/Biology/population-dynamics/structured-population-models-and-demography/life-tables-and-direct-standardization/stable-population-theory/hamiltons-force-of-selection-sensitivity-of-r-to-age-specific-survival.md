# Hamilton's force of selection on age-specific survival

Consider continuous age $x$ with mortality rate $\mu(x) \ge 0$, locally integrable, survivorship $l(x) = \exp(-\int_0^x \mu)$, maternity function $m(x) \ge 0$ measurable such that $l m$ satisfies the hypotheses of [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md), population growth rate $r$ given by the Euler–Lotka equation $\int_0^\infty e^{-ra} l(a) m(a)\, da = 1$, and generation time $\bar A = \int_0^\infty a\, e^{-ra} l(a) m(a)\, da > 0$. Implicit differentiation of the Euler–Lotka equation gives Hamilton's sensitivities (Caswell 2019, eq. (3.22) for mortality and eq. (3.25) for fertility):

$$\frac{dr}{d\mu(x)} = -\frac{1}{\bar A}\int_x^\infty e^{-ra} l(a) m(a)\, da, \qquad \frac{dr}{dm(x)} = \frac{e^{-rx} l(x)}{\bar A},$$

where $dr/d\mu(x)$ is the response of $r$ to a unit impulse of mortality at age $x$ and $dr/dm(x)$ the response to a unit impulse of fertility there, in the sense made precise in
[Sensitivity of the Lotka root to survival and fertility at one age](sensitivity-of-the-lotka-root-to-survival-and-fertility-at-one-age.md). The magnitude $|dr/d\mu(x)|$ equals $1/\bar A$ for every age $x$ such that $e^{-ra} l(a) m(a)$ vanishes almost everywhere on $[0, x]$, is non-increasing in $x$, and is strictly smaller at $y$ than at $x < y$ whenever $e^{-ra} l(a) m(a)$ is not almost everywhere zero on $(x, y)$: the force of selection on survival declines with age once reproduction has begun (Hamilton 1966, as presented by Caswell 2019, Sec. 3.2).

If $B = \int_0^\infty e^{-ra} l(a)\, da$ is finite, put $b = 1/B$ (birth rate), $c(x) = b\, e^{-rx} l(x)$ (stable age density) and $v(x) = \frac{e^{rx}}{l(x)} \int_x^\infty e^{-ra} l(a) m(a)\, da$ (reproductive value). Then $\frac{dr}{d\mu(x)} = -\frac{c(x)\, v(x)}{b \bar A}$ and $\frac{dr}{dm(x)} = \frac{c(x)}{b \bar A}$ (Caswell 2019, eqs. (3.7)–(3.8)).

## Depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md)

## Proof depends on

- [Sensitivity of the Lotka root to survival and fertility at one age](sensitivity-of-the-lotka-root-to-survival-and-fertility-at-one-age.md)

## Sources

- H. Caswell, *Sensitivity Analysis: Matrix Methods in Demography and Ecology*, Springer, 2019, Sec. 3.2, eqs. (3.1)–(3.25). <https://doi.org/10.1007/978-3-030-10534-1>
- Original result: W. D. Hamilton, The moulding of senescence by natural selection, J. Theor. Biol. 12 (1966), 12–45. <https://doi.org/10.1016/0022-5193(66)90184-6> The sensitivity formulas follow Caswell (2019), Sec. 3.2.

## Related topics

- [Implicit differentiation of the Euler–Lotka root](euler-lotka-implicit-derivative.md), for other smooth changes of survivorship and maternity
- [Leslie growth-factor sensitivity to an age-specific survival probability](leslie-survival-growth-sensitivity.md), for discrete age: it gives the derivative of the growth factor $\lambda$ per step, and the one of $r = \log \lambda$ follows by the chain rule
