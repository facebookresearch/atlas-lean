# Compatibility and constant for radial Neumann data

Suppose $u$ is harmonic in the disk of radius $a$, regular at the center, with continuous radial Neumann datum $h$. Such a solution requires

$$\int_0^{2\pi}h(\theta)\,d\theta=0.$$

The datum determines $u$ only up to addition of a constant. The normalization $\int_{x^2+y^2<a^2}u(x,y)\,dx\,dy=0$ fixes that constant. In the exterior, a solution bounded at infinity likewise requires zero mean for $h$; imposing $u(r,\theta)\to0$ as $r\to\infty$ fixes the constant there.

## Depends on

- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)
- [Increasing-radius derivative on a circle](increasing-radius-derivative-on-a-circle.md)
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Fourier series of a square-integrable function converge in L²](../../../harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-series-converges-in-l2.md): the nonconstant circle characters have zero integral.

## Expansion

Attach the separated expansions regular at the center and bounded at infinity, including the absence of a logarithmic zero mode, used in (6.4.10)–(6.4.11) and (6.5.3), pp. 227, 230–232.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=240), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.5.1, pp. 230–232, (6.5.3)–(6.5.5), (6.5.8); bounded exterior modes (6.4.11), p. 227. The normalization uses the vanishing of the nonconstant angular averages; the constant term in (6.4.10) is $A_0/2$.
