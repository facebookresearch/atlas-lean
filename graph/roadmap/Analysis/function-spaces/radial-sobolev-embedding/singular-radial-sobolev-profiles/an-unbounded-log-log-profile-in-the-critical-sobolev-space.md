# A log-log singularity at the critical Sobolev exponent

In dimension $n\ge2$ let $B=\{x\in\mathbb R^n:\lVert x\rVert<1\}$. Define a real function on $B$ by $v(0)=0$ and

$$
v(x)=\log\!\left(\log\!\left(1+\frac{1}{\lVert x\rVert}\right)\right)
\qquad (0<\lVert x\rVert<1).
$$

Then $v\in W^{1,n}(B)$, but $v\notin L^\infty(B)$: there is no finite bound for $|v|$ outside a Lebesgue-null subset of $B$.

## Depends on

- [Real $n$-space with the Euclidean norm](../rn.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Real logarithm](../../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)
- [Sobolev class `W^{k,p}(U)`](../../sobolev-classes-on-space-time-cylinders/mem-sobolev-on.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md)
- [Essential supremum of a function](../../../../MeasureTheory/lp-spaces/essential-supremum/ess-sup.md)
- [Weak derivative of order `m` on a set](../../sobolev-classes-on-space-time-cylinders/is-weak-deriv-on.md): take a coordinate multi-index of order one. Both $v$ and the proposed partial derivative must be locally integrable on $B$, as required by `CylinderSobolev.IsWeakDerivOn`.

## Proof depends on

- [Fréchet derivative of the norm at a nonzero point](../../../hilbert-spaces/derivatives-of-the-norm/has-fderiv-at-norm.md): differentiate the radial profile away from the origin.
- [Radial integrability on an open ball](../../../../MeasureTheory/haar-measure/radial-integrability-on-an-open-ball.md): apply with Lebesgue measure to the $n$th powers of the absolute value and of the classical gradient norm.
- [Change of variables in the Lebesgue integral on the line](../../../real-functions/integration/change-of-variables-on-an-interval.md): use $r=e^{-t}$ in the gradient integral near zero.
- [$L^q \subseteq L^p$ for a finite measure and $p \le q$](../../../../MeasureTheory/lp-spaces/inclusions-between-lp-spaces/finite-measure-spaces/mono-exponent.md): Lebesgue measure restricted to $B$ is finite. Apply the inclusion with $q=n$ and $p=1$ to $v$ and each component $g_i$ of the gradient candidate. Their integrability on $B$ implies local integrability there.
- [Unification of Green's, Stokes', divergence, and Cauchy integral theorems](../../../../LinearAlgebra/bilinear-and-quadratic-forms/clifford-algebras-and-spin-geometry/geometric-algebra-and-calculus/unification-of-green-stokes-divergence-and-cauchy-theorems.md): use the Gauss formula on an annulus for a coordinate vector field multiplied by $v$ and a compactly supported smooth test function.
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): for a test function $\varphi$, dominate the two volume terms by $\|\partial_i\varphi\|_\infty |v|$ and $\|\varphi\|_\infty |g_i|$ as the inner radius tends to zero.
- [Atomless measures have null singletons](../../../../MeasureTheory/measures/atomless-measures/null-singleton-class.md): removing the origin from a ball of positive Lebesgue measure does not change its measure.

## Expansion

Establish the two weighted integrability estimates near zero. For the gradient, compare the transformed tail with $t^{-n}$. Control the inner boundary term by the surface area times the absolute value of the profile at the inner radius, and show it tends to zero. Finally, for every finite bound exhibit a punctured ball of positive measure where the bound fails.

## Sources

- Mathlib, [`measure_ball_lt_top`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/Typeclasses/Finite.lean#L374-L375), [`MemLp.integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/L1Space/Integrable.lean#L680-L682) and [`IntegrableOn.locallyIntegrableOn`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LocallyIntegrable.lean#L118-L119), for the finite-measure and local integrability steps.
- Juha Kinnunen, *Sobolev Spaces*, Aalto University, 2026 (PDF of 20 September 2026), [§1.2, Example 1.12, p. 8](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=11) (the displayed single-centre function and its two membership assertions); [Definition 1.8, pp. 4–5](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=7) (first-order Sobolev space).
- Kinnunen, same edition, [§1.1, Definition 1.2, p. 2](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=5) and [§1.2, Example 1.10, (1.11) and its limit, pp. 6–7](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=9). The annular argument there is for an inverse power, not the logarithmic profile.
- Mathlib, [`Real.hasDerivAt_log`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Deriv.lean#L53-L54) for differentiation, [`tendsto_log_mul_rpow_nhdsGT_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Pow/Asymptotics.lean#L398-L401) for logarithmic growth at zero and [`integrableOn_Ioi_rpow_of_lt`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/ImproperIntegrals.lean#L136-L138) for the power tail.
- Mathlib, [`Real.tendsto_log_atTop`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/Basic.lean#L350-L351) and [`Metric.measure_ball_pos`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/OpenPos.lean#L211-L212) for divergence of the logarithm and positivity of ball measure.
