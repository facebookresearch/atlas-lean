# Uniqueness of classical solutions of the one-dimensional Klein–Gordon equation

Let $m$ be a real number, and let $u$ and $v$ be classical solutions on $\mathbb R^2$ of the one-dimensional Klein–Gordon equation $u_{tt}=u_{xx}-m^2u$, in the sense of [The one-dimensional Klein–Gordon equation on the whole line](one-dimensional-klein-gordon-equation.md). If they have the same initial displacement and the same initial velocity, that is, $u(x,0)=v(x,0)$ and $u_t(x,0)=v_t(x,0)$ for every $x\in\mathbb R$, then $u(x,t)=v(x,t)$ for every $(x,t)\in\mathbb R^2$, at negative times as well as positive ones.

## Depends on

- [The one-dimensional Klein–Gordon equation on the whole line](one-dimensional-klein-gordon-equation.md)
- [Partial derivative](../../function-spaces/sobolev-embedding-theorem/partial-deriv.md)

## Proof depends on

- [Symmetry of mixed partial derivatives (Clairaut's theorem)](../../real-functions/multivariable-calculus/partial-and-directional-derivatives/partial-derivatives-and-symmetry-of-mixed-partia/iterated-partial-deriv-commute.md): $w_{xt}=w_{tx}$ for the difference $w=u-v$.
- [Parameter derivative of a fixed-interval integral](../../../MeasureTheory/integration/differentiation-under-the-integral-sign/parameter-derivative-of-a-fixed-interval-integral.md): the time derivative of the local energy integral at fixed endpoints.
- [Derivative of an interval integral at the upper endpoint](../../real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md): the derivative of the local energy integral in its endpoint.
- [Adding the two partial derivatives](../../calculus-in-normed-spaces/frechet-derivatives/geometry-and-regularity-of-first-derivatives/strict-differentiation-from-continuous-partials/adding-the-two-partial-derivatives.md): the energy integral, as a function of time and endpoint, is differentiable.
- [Fréchet derivative of a composition](../../calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md): the energy on the shrinking interval, and the time reversal $t\mapsto-t$.
- [Integral of a derivative on an ordered interval](../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): for $\int_a^b\partial_x(w_tw_x)\,dx$ and for $w(x_0,t)-w(x_0,0)$.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): an energy with nonpositive derivative does not increase.
- [Integral of a nonnegative integrable function](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/of-real-integral-eq-lintegral-of-real.md): the energy, a Bochner integral, equals the extended nonnegative integral of the density.
- [A nonnegative function with integral zero vanishes almost everywhere](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-eq-zero-iff.md): the energy density vanishes once the energy does.
- The derivative of a constant function is zero; the inequality $2|pq|\le p^2+q^2$; continuity of $\int_{x_0}^{s}g(x,t)\,dx$ in $(t,s)$ for continuous $g$; a strict derivative is a derivative; a continuous function vanishing almost everywhere on an interval vanishes on it (plain text).

## Related topics

- [Finite speed of propagation and domain of dependence for the wave equation](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/finite-speed-of-propagation-for-wave-equation.md): the same energy on backward cones, for the wave equation in any dimension.

## Expansion

- Formalize uniqueness for the one-dimensional Klein–Gordon equation by the energy on backward cones.

## Sources

- The result is derived here.
