/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Linear IS-LM system and policy comparative statics

IS: `Y + b * r = A`. LM: `k * Y - h * r = M`. Under the slope signs `0 < b`,
`0 < h`, `0 < k` the system matrix `[[1, b], [k, -h]]` is nonsingular, with explicit
solution `Y = (h * A + b * M) / (h + b * k)`, `r = (k * A - M) / (h + b * k)`.
Fiscal expansion raises `Y` and `r`; monetary expansion raises `Y` and lowers `r`.

## Main results

* `MathlibExt.Economics.Macro.ISLM.islm_solution`: explicit solution.
* `MathlibExt.Economics.Macro.ISLM.islm_fiscal_expansion`: fiscal comparative statics.
* `MathlibExt.Economics.Macro.ISLM.islm_monetary_expansion`: monetary comparative statics.
-/

namespace MathlibExt.Economics.Macro.ISLM

/-- The linear IS-LM system. Parameters, unrestricted in the definition and positive in the
results on the system: `b` is the interest sensitivity of
investment/demand, `h` the interest sensitivity of money demand, `k` the income
sensitivity of money demand. Variables: `Y` output, `r` interest rate. Exogenous:
`A` autonomous spending (IS intercept), `M` real money supply (LM intercept).
IS: `Y + b * r = A`. LM: `k * Y - h * r = M`.
In matrix form the system matrix is `[[1, b], [k, -h]]` with determinant `-(h + b * k)`. -/
def IsISLM (b h k A M Y r : ℝ) : Prop :=
  Y + b * r = A ∧ k * Y - h * r = M

/-- **IS-LM solution (MA06.T02).** Under the slope-sign restrictions `0 < b`, `0 < h`,
`0 < k`, the nonsingular system has the explicit solution
`Y = (h * A + b * M) / (h + b * k)` and `r = (k * A - M) / (h + b * k)`.
This is the explicit 2x2 Cramer-rule solution, proved by elimination on the two scalar
equations. It develops no general matrix-inversion theory, and it neither uses nor
reproves `Matrix.mul_nonsing_inv` (which states `A * A⁻¹ = 1`, not the solution formula);
the scalar solution is the usable form. -/
theorem islm_solution {b h k A M Y r : ℝ} (hb : 0 < b) (hh : 0 < h) (hk : 0 < k)
    (hsys : IsISLM b h k A M Y r) :
    Y = (h * A + b * M) / (h + b * k) ∧ r = (k * A - M) / (h + b * k) := by
  obtain ⟨hIS, hLM⟩ := hsys
  have hpos : 0 < h + b * k := by positivity
  have hne : h + b * k ≠ 0 := ne_of_gt hpos
  have hY : (h + b * k) * Y = h * A + b * M := by
    linear_combination h * hIS + b * hLM
  have hr : (h + b * k) * r = k * A - M := by
    linear_combination k * hIS - hLM
  constructor
  · rw [eq_div_iff hne]
    linear_combination hY
  · rw [eq_div_iff hne]
    linear_combination hr

/-- Suppose `0 < b`, `0 < h`, `0 < k` and two IS-LM solutions share these slopes. A strict
inequality between their `h * A + b * M` numerators implies the corresponding strict inequality
in output, and a strict inequality between their `k * A - M` numerators implies the
corresponding strict inequality in the interest rate. -/
private lemma islm_lt_of_numerator_lt {b h k A₁ A₂ M₁ M₂ Y₁ Y₂ r₁ r₂ : ℝ} (hb : 0 < b)
    (hh : 0 < h) (hk : 0 < k) (h₁ : IsISLM b h k A₁ M₁ Y₁ r₁) (h₂ : IsISLM b h k A₂ M₂ Y₂ r₂) :
    (h * A₁ + b * M₁ < h * A₂ + b * M₂ → Y₁ < Y₂) ∧ (k * A₁ - M₁ < k * A₂ - M₂ → r₁ < r₂) := by
  obtain ⟨hY₁, hr₁⟩ := islm_solution hb hh hk h₁
  obtain ⟨hY₂, hr₂⟩ := islm_solution hb hh hk h₂
  have hpos : 0 < h + b * k := by positivity
  rw [hY₁, hY₂, hr₁, hr₂]
  exact ⟨fun hY => div_lt_div_of_pos_right hY hpos, fun hr => div_lt_div_of_pos_right hr hpos⟩

/-- **Fiscal expansion (MA06.T02).** For `0 < b`, `0 < h`, `0 < k` and solutions of the system,
holding the money supply fixed, a rise in autonomous
spending raises both output and the interest rate. -/
theorem islm_fiscal_expansion {b h k A₁ A₂ M Y₁ Y₂ r₁ r₂ : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hk : 0 < k) (hA : A₁ < A₂) (h₁ : IsISLM b h k A₁ M Y₁ r₁)
    (h₂ : IsISLM b h k A₂ M Y₂ r₂) : Y₁ < Y₂ ∧ r₁ < r₂ := by
  obtain ⟨hY, hr⟩ := islm_lt_of_numerator_lt hb hh hk h₁ h₂
  exact ⟨hY (by linarith [mul_lt_mul_of_pos_left hA hh]),
    hr (by linarith [mul_lt_mul_of_pos_left hA hk])⟩

/-- **Monetary expansion (MA06.T02).** For `0 < b`, `0 < h`, `0 < k` and solutions of the
system, holding autonomous spending fixed, a rise in the
money supply raises output and lowers the interest rate. -/
theorem islm_monetary_expansion {b h k A M₁ M₂ Y₁ Y₂ r₁ r₂ : ℝ} (hb : 0 < b) (hh : 0 < h)
    (hk : 0 < k) (hM : M₁ < M₂) (h₁ : IsISLM b h k A M₁ Y₁ r₁)
    (h₂ : IsISLM b h k A M₂ Y₂ r₂) : Y₁ < Y₂ ∧ r₂ < r₁ := by
  exact ⟨(islm_lt_of_numerator_lt hb hh hk h₁ h₂).1 (by linarith [mul_lt_mul_of_pos_left hM hb]),
    (islm_lt_of_numerator_lt hb hh hk h₂ h₁).2 (by linarith)⟩

end MathlibExt.Economics.Macro.ISLM
