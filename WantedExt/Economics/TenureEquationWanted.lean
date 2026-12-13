/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace MathlibExt.Economics.TenureEquationWanted

/-- **Diffusion coefficient of the tenure equation.** For real $s$ and $p$,
$\Sigma(p) = \tfrac12 s^2 p^2 (1 - p)^2$.

Source: G. Moscarini, "Job matching and the wage distribution", Econometrica
73(2):481–516, 2005, https://doi.org/10.1111/j.1468-0262.2005.00586.x, Section 4 and
Lemma 1. -/
noncomputable def tenureDiffusion (s p : ℝ) : ℝ :=
  1 / 2 * s ^ 2 * p ^ 2 * (1 - p) ^ 2

/-- **Exponent of the tenure closed form.** For real $s$ and $\delta$,
$a = \tfrac12 - \sqrt{1/4 + 2\delta/s^2}$.

Source: G. Moscarini, "Job matching and the wage distribution", Econometrica
73(2):481–516, 2005, https://doi.org/10.1111/j.1468-0262.2005.00586.x, Section 4 and
Lemma 1. -/
noncomputable def tenureExponent (s δ : ℝ) : ℝ :=
  1 / 2 - Real.sqrt (1 / 4 + 2 * δ / s ^ 2)

/-- **Closed-form candidate for the tenure equation.** For real $s$, $\delta$, $\underline p$
and $p$, with $a$ the tenure exponent of $s$ and $\delta$,
$\tau(p) = \frac{1}{\delta}\bigl[1 - (p/\underline p)^{a}\,((1-p)/(1-\underline p))^{1-a}\bigr]$,
where $x^y$ is the real power.

Source: G. Moscarini, "Job matching and the wage distribution", Econometrica
73(2):481–516, 2005, https://doi.org/10.1111/j.1468-0262.2005.00586.x, Section 4 and
Lemma 1. -/
noncomputable def tenureClosedForm (s δ plo p : ℝ) : ℝ :=
  δ⁻¹ * (1 - (p / plo) ^ tenureExponent s δ *
    ((1 - p) / (1 - plo)) ^ (1 - tenureExponent s δ))

/-- **The tenure equation has a closed-form solution.** For `s, δ > 0` and threshold
belief `plo ∈ (0, 1)`, with `Σ = tenureDiffusion s`, `a = tenureExponent s δ` and
`τ = tenureClosedForm s δ plo`, the boundary value problem `Σ(p) τ''(p) - δ τ(p) = -1`
on `(plo, 1)` with `τ(plo) = 0` and `τ` bounded near `1` is solved by the closed form
`τ(p) = (1/δ)[1 - (p/plo)^a ((1-p)/(1-plo))^(1-a)]`, which is strictly increasing and
strictly concave on `[plo, 1)` with `τ(p) → 1/δ` as `p → 1`.

The displayed function is twice continuously differentiable on `(plo, 1)`. Boundedness
and the limit at `1` are taken from the left.

Source: G. Moscarini, "Job matching and the wage distribution", Econometrica
73(2):481–516, 2005, https://doi.org/10.1111/j.1468-0262.2005.00586.x, Section 4 and
Lemma 1: the equation for expected residual tenure and its closed form. -/
theorem_wanted tenureEquation_closedForm_solution
    (s δ plo : ℝ) (hs : 0 < s) (hδ : 0 < δ) (hplo : plo ∈ Set.Ioo 0 1) :
    ContDiffOn ℝ 2 (tenureClosedForm s δ plo) (Set.Ioo plo 1) ∧
    (∀ p ∈ Set.Ioo plo 1,
      tenureDiffusion s p * deriv (deriv (tenureClosedForm s δ plo)) p -
        δ * tenureClosedForm s δ plo p = -1) ∧
    tenureClosedForm s δ plo plo = 0 ∧
    (∃ M : ℝ, ∀ᶠ p in nhdsWithin (1 : ℝ) (Set.Iio 1),
      |tenureClosedForm s δ plo p| ≤ M) ∧
    StrictMonoOn (tenureClosedForm s δ plo) (Set.Ico plo 1) ∧
    StrictConcaveOn ℝ (Set.Ico plo 1) (tenureClosedForm s δ plo) ∧
    Filter.Tendsto (tenureClosedForm s δ plo)
      (nhdsWithin (1 : ℝ) (Set.Iio 1)) (nhds (1 / δ))

end MathlibExt.Economics.TenureEquationWanted
