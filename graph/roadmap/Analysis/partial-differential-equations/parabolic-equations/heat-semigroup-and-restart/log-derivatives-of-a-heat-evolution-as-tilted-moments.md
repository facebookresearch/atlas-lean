# Log-derivatives of a heat evolution as tilted moments

In the setting of [the heat evolution of a finite measure](heat-evolution-of-a-finite-measure-is-positive-and-twice-differentiable.md), fix $x\in\mathbb R^n$, put $s=2kt$ and let $\nu_x$ be the probability measure $K_t(x-y)\,d\mu(y)/u(x)$. Then $\nu_x$ has finite moments of every order, and its mean $m$ and covariance matrix $C$ are

$$
m=x+s\nabla\log u(x),\qquad C=sI+s^2\nabla^2\log u(x).
$$

## Depends on

- [The heat evolution of a finite measure is positive and twice differentiable](heat-evolution-of-a-finite-measure-is-positive-and-twice-differentiable.md): the setting, the function $u$.
- [Covariance matrix](../../../../Probability/high-dimensional-probability/log-concave-laws-and-the-kls-conjecture/isotropic-constant-of-log-concave-laws/covariance-matrix.md)
- [Hessian matrix](../../../real-functions/multivariable-calculus/taylor-expansions-and-second-derivatives/hessian-matrix/hessian-matrix.md)

## Proof depends on

- [The heat evolution of a finite measure is positive and twice differentiable](heat-evolution-of-a-finite-measure-is-positive-and-twice-differentiable.md): the gradient and Hessian of $u$ as integrals, and $u>0$.
- [Derivative of the real logarithm of a function](../../../ordinary-differential-equations/mechanical-and-engineering-models/rocket-ascent-losses/derivative-of-the-real-logarithm-of-a-function.md): the partial derivatives of $\log u$.
- [Derivative of a pointwise reciprocal](../../../../Physics/physical-cosmology/binary-pulsar-timing/derivative-of-a-pointwise-reciprocal.md): the derivative of $1/u$, for the quotient $\partial_iu/u$.
- [Derivative of a product of functions with values in a normed algebra](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md): the product $\partial_iu\cdot(1/u)$.
- [Integrating against a measure with a density](../../../../MeasureTheory/absolute-continuity-densities/measures-with-a-density/lintegral-with-density-eq-lintegral-mul.md): nonnegative integrals against the tilted measure.
- Bochner integrals against a measure with a density (Mathlib, `MeasureTheory.integral_withDensity_eq_integral_smul`).
- For each $j$, $|z|^je^{-|z|^2/(4kt)}$ is bounded on $\mathbb R^n$ (plain text).

## Expansion

- Formalize the log-derivatives of a heat evolution as tilted moments.

## Sources

- The result is derived here.
