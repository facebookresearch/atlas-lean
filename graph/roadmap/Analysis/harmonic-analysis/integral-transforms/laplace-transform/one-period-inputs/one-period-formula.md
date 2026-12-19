# One period determines the Laplace transform of a periodic input

Let $P>0$ and let $f:[0,\infty)\to\mathbb R$ be piecewise continuous on compact intervals, with $f(t+P)=f(t)$ for every $t\ge0$. For real $s>0$ the one-sided Laplace integral converges absolutely, and

$$\int_0^\infty e^{-st}f(t)\,dt=\frac{\displaystyle\int_0^P e^{-st}f(t)\,dt}{1-e^{-sP}}.$$

The period need not be the smallest positive period. No convergence at $s=0$ is asserted.

## Depends on

- [Convergence of the Laplace transform](../laplace-convergent.md)
- [The one-sided Laplace transform](../laplace.md)
- [Piecewise Continuous On Nonneg](../../../../control-theory/optimal-robust-and-adaptive-control/adaptive-control/piecewise-continuous-on-nonneg.md)
- [Oriented interval integral](../../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Convergence of the Laplace transform under an exponential bound](../laplace-convergent-of-norm-le-exp.md): a piecewise continuous function on one closed period is bounded and measurable; periodicity gives the same bound on the half-line, so use exponential growth rate zero.
- [Change of variables on an injective differentiable image](../../../../real-functions/multivariable-calculus/integration-in-several-variables/change-of-variables-on-an-injective-differentiable-image.md): split the absolutely convergent integral at $P$ and translate the tail by $P$. The real translation has derivative one.
- [Addition law for the complex exponential](../../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-and-complex-exponential-functions/addition-law-for-the-complex-exponential.md): scalar exponential addition across consecutive periods.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), sixth edition, version 6.11, §6.2.6, pp. 305–306, splitting the integral at the period and solving for the transform; §6.1.2, pp. 296–297, for the piecewise continuous existence setting. The finite-interval splitting and translation rules in pinned Mathlib are [interval additivity](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L1099 "intervalIntegral.integral_add_adjacent_intervals") and [interval translation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/IntervalIntegral/Basic.lean#L959 "intervalIntegral.integral_comp_add_right").
