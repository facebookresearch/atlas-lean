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

- [The derivative of a periodic function is periodic](../../../special-functions/elliptic-functions/steps-towards-the-argument-principle-for-ellipti/deriv.md): apply twice to keep the period $T$ in the second derivative.
- [Boundedness and continuity of linear maps](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-iff-continuous.md): use the second derivative term of the $C^2$ norm to control $v\mapsto v''$ as a map into $Y_T$.
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md): apply to sine between the original and perturbed angles at each time, using the Lipschitz bound for cosine to control the remainder uniformly.
- [Operator norm of a bounded linear map](../../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): use the operator norm to test continuity of the pointwise cosine multiplier as the angle varies.
- [Fréchet derivative of a sum](../fr-chet-differentiability/sum.md): combine the second derivative operator and the pointwise sine term at the zero angle.

## Expansion

Bundle second differentiation as a bounded linear map from $X_T$ to $Y_T$. For $u,h\in X_T$, bound the supremum norm of the remainder after subtracting $t\mapsto \cos(u(t))h(t)$ from the increment of the pointwise sine map by a constant times $\|h\|_{C^2}^2$. Show that the multiplier depends continuously on $u$ in the operator norm from $X_T$ to $Y_T$, then specialize at rest.

## Sources

- John K. Hunter and Bruno Nachtergaele, [*Applied Analysis*, Chapter 13](https://www.math.ucdavis.edu/~hunter/book/ch13.pdf#page=21), World Scientific, 2001, §13.4, Example 13.21, p. 397, (13.31) and the periodic spaces; p. 398, the forcing map, continuous differentiability and the derivative at the zero solution.
- Mathlib: [Derivative of real sine](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Deriv.lean#L331-L332 "Real.hasDerivAt_sin") and [cosine at zero](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L597 "Real.cos_zero"): the scalar multiplier at rest is one.
- Mathlib: [Derivative of a bounded linear map](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/FDeriv/Linear.lean#L61-L62 "ContinuousLinearMap.hasFDerivAt"): the bounded second-derivative operator contributes itself.
- Mathlib: [`Real.abs_cos_le_one`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/Trigonometric.lean#L679-L680) and [`Real.abs_cos_sub_cos_le`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean#L283-L284) for the scalar bound and the Lipschitz estimate.
- ATLAS, `MathlibExt.Analysis.Calculus.PendulumForcing.PeriodicC2`: [`deriv2PC`](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/Analysis/Calculus/PendulumForcing.lean#L313-L319) for the codomain, [`deriv_deriv_coe_add` and `deriv_deriv_coe_smul`](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/Analysis/Calculus/PendulumForcing.lean#L339-L347) for linearity, and [`norm_def`](https://github.com/facebookresearch/atlas-lean/blob/ed6098ba4cd78163f76f669d562f2a72730c5a91/library/MathlibExt/Analysis/Calculus/PendulumForcing.lean#L390-L394) for the three summands of the norm.

## Related topics

- [The reaction term inherits the Hölder remainder of the kinetics](../../../partial-differential-equations/nonlinear-turing-instability/norm-nemytskii-sub-le.md)
