# One fixed compact wave datum attaining the sharp equipartition time

For every wave speed $c>0$ and every $R>0$ there is a single pair of smooth, compactly supported real functions $g,h$ on $\mathbb R^3$ with

$$
\operatorname{diam}(\operatorname{supp}g\cup\operatorname{supp}h)=2R.
$$

For this pair, let $u\in C^2(\mathbb R\times\mathbb R^3;\mathbb R)$ be the solution of $u_{tt}=c^2\Delta_xu$ with $u(0,x)=g(x)$ and $u_t(0,x)=h(x)$. Write

$$
K(t)=\tfrac12\int_{\mathbb R^3}u_t(t,x)^2\,dx,\qquad
V(t)=\tfrac{c^2}{2}\int_{\mathbb R^3}|\nabla_xu(t,x)|^2\,dx.
$$

For every real $a$ with $0\le a < R/c$ there is a time $t$ such that

$$
a < t < R/c\qquad\text{and}\qquad K(t)\ne V(t).
$$

The data do not depend on $a$. The unequal energies occur arbitrarily close to $R/c$ from below, not at the cutoff.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](classical-wave-cauchy-problem.md) and [Energy density and flux of a classical scalar wave](../classical-wave-energy-conservation/energy-density-and-flux-of-a-classical-wave.md) for speed $c$.
- [Test function on an open set](../../../elliptic-equations/weak-solutions-of-elliptic-equations/is-test-function-on.md) and [Diameter of a set](../../../../fixed-point-theory/browder-g-hde-kirk-fixed-point-theorem/metric-diameter.md) for the closed supports.

## Proof depends on

- [Doubled-time wave pairing and the diameter threshold](doubled-time-wave-pairing-and-the-diameter-threshold.md) for the energy difference and equality at the cutoff.
- [Standard Friedrichs mollifier on Euclidean space](../../../../function-spaces/sobolev-spaces-and-variational-foundations/standard-mollifier-on-euclidean-space.md) for a velocity positive throughout the open ball of radius $R$.
- [Kirchhoff’s formula for the three-dimensional wave equation](kirchhoff-formula.md), [Spherical mean](spherical-mean.md) and [Fubini's theorem for iterated integrals](../../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md) for the integral of the velocity against the displacement at a later time.
- [Parameter derivative of an integral under a dominated derivative](../../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md) and [Mean value theorem for real functions](../../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for the derivative of that integral.

## Expansion

Fix zero displacement and a velocity whose closed support is the full ball. Compare overlap of the open balls at separations below $2R$ with tangency at $2R$. Locate a nonzero derivative strictly between $2a$ and $2R/c$ for every admissible $a$.

## Sources

Sharpness for one fixed pair of data is derived here. For the Cauchy problem and energy conventions: Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=293), University of Toronto APM346, snapshot of 7 June 2021, §9.1.2, (9.1.10), printed p. 283, and §9.2.1, (9.2.2), printed p. 289 (not read; unverified).
