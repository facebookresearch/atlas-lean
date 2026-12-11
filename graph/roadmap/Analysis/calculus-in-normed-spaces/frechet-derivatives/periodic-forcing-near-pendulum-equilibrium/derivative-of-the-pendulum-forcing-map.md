# Derivative of the pendulum forcing map at rest

For $T>0$, the periodic pendulum forcing map $F_T:X_T\to Y_T$ is continuously Fréchet differentiable. At the zero angle function its derivative sends each $v\in X_T$ to the periodic function

$$
(DF_T(0)v)(t)=v''(t)+v(t).
$$

## Depends on

- [Periodic pendulum forcing map](periodic-pendulum-forcing-map.md)
- [Fréchet derivative at a point](../derivative-at-a-point.md)
- [Continuous differentiability on a set](../../smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Derivative of real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L331 "Real.hasDerivAt_sin") and [cosine at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L597 "Real.cos_zero"): the scalar multiplier at rest is one.
- [Derivative of a bounded linear map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Linear.lean#L61 "ContinuousLinearMap.hasFDerivAt"): the bounded second-derivative operator contributes itself.

## Expansion

Attach differentiability of the pointwise sine term between the periodic function spaces and bounded linearity of the second-derivative term used in Example 13.21, p. 398.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=21), World Scientific, §13.4, Example 13.21, p. 398, differentiability assertion and the derivative at the zero solution following (13.31).

## Related topics

- [The reaction term inherits the Hölder remainder of the kinetics](../../../partial-differential-equations/nonlinear-turing-instability/norm-nemytskii-sub-le.md)
