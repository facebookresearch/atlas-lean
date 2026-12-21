# Interior heat forcing with a homogeneous half-line wall

Let $u$ be a classical solution of $u_t-ku_{xx}=f$ on $x>0$ with initial temperature $g$ and homogeneous Dirichlet or Neumann data at zero. Take $u$ and $g$ in the sub-Gaussian growth class and $f$ continuous with the same spatial growth bound uniformly on each finite time interval. With $G=G_D$ for the Dirichlet wall and $G=G_N$ for the Neumann wall, for $x,t>0$ one has

$$u(x,t)=\int_0^\infty G(x,y,t)g(y)\,dy+\int_0^t\!\int_0^\infty G(x,y,t-\tau)f(y,\tau)\,dy\,d\tau.$$

The elapsed time in the source kernel is $t-\tau$, and both spatial integrals use only the positive half-line.

## Depends on

- [Heat data at the left end of a half-line](heat-data-at-the-left-end-of-a-half-line.md)
- [Reflected heat kernels on the positive half-line](reflected-heat-kernels-on-the-positive-half-line.md)
- [Lebesgue integral](../../../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lebesgue-integral.md)
- [Oriented interval integral](../../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Heat Duhamel](../../../heat-kernel-duhamel-integral/heat-duhamel.md): the whole-line operator integrates the heat evolution of each signed source slice for the remaining time; this definition by itself is not a representation or regularity theorem.
- [Boundary values and masses of the reflected kernels](boundary-values-and-masses-of-the-reflected-kernels.md)
- [The heat solution at positive times](../heat-solution-of-pos.md) and [Change of variables in the Lebesgue integral on the line](../../../../../real-functions/integration/change-of-variables-on-an-interval.md): in the whole-line Gaussian convolution, split at zero and reflect the negative half. For signed integrable data apply the substitution to positive and negative parts. The reflected source contributes with a minus sign in the odd case and a plus sign in the even case; the same split applies to the initial data.

## Expansion

Attach the half-line representation step from Theorem 3.2.1, p. 110; the stated forcing bounds are working restrictions here, and the theorem gives no regularity argument for an odd continuation with a jump at the wall.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=120), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §3.2.3, Theorem 3.2.1, (3.2.16)–(3.2.17), p. 110; §3.2.1, (3.2.4)–(3.2.5), p. 107; whole-line Duhamel formula (3.1.20), p. 105. The two convolution terms are stated in Theorem 3.2.1. Its whole-line input is Theorem 3.1.4, (3.1.20), p. 105; Exercise 3.1.1 there assigns the Duhamel justification. Neither theorem specifies the continuous, finite-time-uniform sub-Gaussian class for the forcing used here.
