# Hamilton's force of selection on age-specific survival

Consider continuous age $x$ with mortality rate $\mu(x)$, survivorship $l(x) = \exp(-\int_0^x \mu)$, maternity function $m(x)$, population growth rate $r$ given by the Euler–Lotka equation $\int_0^\infty e^{-ra} l(a) m(a)\, da = 1$, and generation time $\bar A = \int_0^\infty a\, e^{-ra} l(a) m(a)\, da > 0$. Implicit differentiation of the Euler–Lotka equation gives Hamilton's sensitivities (Caswell 2019, eq. (3.22) for mortality and eq. (3.25) for fertility):

$$\frac{dr}{d\mu(x)} = -\frac{1}{\bar A}\int_x^\infty e^{-ra} l(a) m(a)\, da, \qquad \frac{dr}{dm(x)} = \frac{e^{-rx} l(x)}{\bar A},$$

where $dr/d\mu(x)$ is the response of $r$ to a unit impulse of mortality at age $x$. The magnitude $|dr/d\mu(x)|$ equals $1/\bar A$ for every age $x$ before the first age at which $m > 0$, is non-increasing in $x$, and decreases strictly on every interval where $e^{-ra} l(a) m(a)$ is not almost everywhere zero: the force of selection on survival declines with age once reproduction has begun (Hamilton 1966, as presented by Caswell 2019, Sec. 3.2).

## Depends on

- [Lotka's characteristic equation](lotka-characteristic-equation-unique-real-root-r-0-iff-r0-1-dominance.md)

## Expansion

1. Establish the continuous age profile from the mortality tail formula: its magnitude is $1/\bar A$ when there is no discounted maternity below age $x$, and it is non-increasing in $x$. For any two ages $x<y$, the decrease is strict exactly when $\int_x^y e^{-ra}l(a)m(a)\,da>0$. Strict decrease throughout an interval requires this condition on every nondegenerate subinterval; positive mass somewhere in the interval alone does not suffice.
2. The [Leslie survival sensitivity](leslie-survival-growth-sensitivity.md) gives the discrete derivative with respect to $p_i$ for the per-step growth factor $\lambda$. A separate statement for the intrinsic rate $r=\log\lambda$ requires the logarithmic chain rule.

## Proof depends on

- [Growth-rate sensitivity to a mortality impulse](mortality-impulse-growth-sensitivity.md)
- [Growth-rate sensitivity to a fertility impulse](fertility-impulse-growth-sensitivity.md)

## Sources

- H. Caswell, *Sensitivity Analysis: Matrix Methods in Demography and Ecology*, Springer, 2019, Sec. 3.2, eqs. (3.1)–(3.25). <https://doi.org/10.1007/978-3-030-10534-1>
- Original result: W. D. Hamilton, The moulding of senescence by natural selection, J. Theor. Biol. 12 (1966), 12–45. <https://doi.org/10.1016/0022-5193(66)90184-6> The sensitivity formulas follow Caswell (2019), Sec. 3.2.
