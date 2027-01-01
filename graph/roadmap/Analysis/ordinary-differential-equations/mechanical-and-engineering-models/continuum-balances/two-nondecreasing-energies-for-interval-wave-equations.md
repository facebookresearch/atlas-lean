# Two nondecreasing energies for interval wave equations

For $L,c,a>0$ and a real solution $u$ on $0\le x\le L$, write

$$H(t)=\frac12\int_0^L\big(u_t(x,t)^2+c^2u_x(x,t)^2\big)\,dx.$$

Assume $u$ is twice continuously differentiable up to the endpoints on the open time interval under consideration: $u$ and its partial derivatives of order at most two, taken for $0<x<L$, extend continuously to $0\le x\le L$, and values at $x=0$ and $x=L$ mean these extensions. The following two choices give nondecreasing energies for different reasons.

- If $u_{tt}-c^2u_{xx}-a u_t=0$, $u_x(0,t)+b u_t(0,t)=0$ with $b>0$, and $u(L,t)=0$, then $H'(t)=a\int_0^L u_t^2\,dx+bc^2u_t(0,t)^2\ge0$.
- If $u_{tt}-c^2u_{xx}+a u_t=0$, $u(0,t)=0$ and $u_x(L,t)=0$, then $H'(t)=-a\int_0^L u_t^2\,dx$, but $\frac{d}{dt}\big(e^{2at}H(t)\big)=ac^2e^{2at}\int_0^L u_x^2\,dx\ge0$.

## Depends on

- [Continuous differentiability on a set](../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Parameter derivative of an integral under a dominated derivative](../../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-an-integral-under-a-dominated-derivative.md): differentiates $H$ under the integral sign, with a constant bound on the time derivative of the integrand.
- [Heine–Borel theorem: in a proper metric space, compact means closed and bounded](../../../../Topology/metric-spaces/heine-borel.md): the slab $[0,L]\times[t_0-\delta,t_0+\delta]$ is compact.
- [Upper bound for a continuous image of a compact set](../../../../Topology/ordered-topological-spaces/upper-bound-for-a-continuous-image-of-a-compact-set.md): the extended second-order terms are bounded on $[0,L]\times[t_0-\delta,t_0+\delta]$.
- [Lebesgue measure of an open interval](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/open-interval.md): $(0,L)$ has finite measure $L$.
- [Constant functions are integrable on a finite measure space](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integrable-const.md): the constant bound is integrable on $(0,L)$.
- [Almost everywhere strong measurability on a measurable set of continuity](../../../../MeasureTheory/measurable-spaces/strongly-measurable-functions/ae-strong-measurability-on-a-set-of-continuity.md): measurability of the integrands on $(0,L)$.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): derivatives of $u_t^2+c^2u_x^2$ in $t$, of $u_tu_x$ in $x$, and of $e^{2at}H(t)$.
- [Derivative of the real exponential](../../boundary-value-problems-and-sturm-theory/sturm-liouville-dirichlet-problem/green-functions-for-dirichlet-problems/real-exponential-derivative.md): the derivative of the exponential.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md): the derivative of $t\mapsto e^{2at}$.
- [Permuting coordinate differentiations](../../../real-functions/multivariable-calculus/partial-and-directional-derivatives/iterated-coordinate-partials/coordinate-partials-perm.md): $u_{tx}=u_{xt}$ on the open strip, swapping the two coordinates at order two.
- [Integral of a derivative on an ordered interval](../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): $\int_0^L\partial_x(u_tu_x)\,dx$ equals the difference of the boundary values of $u_tu_x$.
- [Interchange of limits and derivatives at interior points](../../../real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md): a vanishing boundary value $u(L,\cdot)$ or $u(0,\cdot)$ forces the boundary value of $u_t$ to vanish.
- [Continuity on a compact uniform space implies uniform continuity](../../../../Topology/uniform-spaces/the-heine-cantor-theorem/continuity-on-a-compact-uniform-space-implies-un.md): uniform convergence of $u_t(x,\cdot)$ to its boundary value on compact time intervals.
- [A function with a derivative at a point is continuous there](../../../calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md): $H$ and $e^{2at}H$ are continuous.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): a nonnegative derivative gives a nondecreasing function.

## Expansion

- Check the two problems, their boundary conditions and the energy functionals against [Victor Ivrii, *Partial Differential Equations* (Problems to §2.7, Problems 7 and 8, pp. 92–93)][ivrii2021pde].

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=102), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026). Problems to §2.7, Problems 7 and 8, printed pp. 92–93, for the setting: the two interval wave problems, their boundary conditions and the energy functionals whose monotonicity is examined. The main result is derived here.

[ivrii2021pde]: https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=102
