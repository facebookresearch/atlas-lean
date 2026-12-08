/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.AnonymousPricingBudgetInverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

/-!
# The functions `R`, `Q` and the constant `C*`

Jin, Lu, Tang and Xiao, *Tight revenue gaps among simple mechanisms*, Theorem 1 and Fact 1:

* `Rgap x = -x log(1 - x⁻²)`, the paper's `R`;
* `Q x = -log(1 - x⁻²) - ½ ∑_{k ≥ 1} k⁻² x⁻²ᵏ` and `cStar = 2 + ∫_{(1, ∞)} (1 - exp(-Q x)) dx`,
  the paper's `Q` and `C*`, re-exported from `AnonymousPricingConstant`.

The analysis of `R` and `Q` is already on `main` in `AnonymousPricingConstant` and
`AnonymousPricingBudgetInverse`, under the name `R` (written `p log(p²/(p² - 1))`) with derivative
`RDeriv`. This file keeps the paper's form `Rgap` and the explicit expression `dRgap`, proves that
they are the same functions as `R` and `RDeriv` at every real number (`Rgap_eq_R`,
`dRgap_eq_RDeriv`), and derives every fact below from the library statements: Fact 1
(`R' = x Q' < 0` on `(1, ∞)`, the limits at `1⁺` and at `∞`), positivity, strict monotonicity and
the attainment of every positive level.

Facts about `Q` and `integrand` alone are not restated here: use `AnonymousPricingConstant.Q_pos`,
`half_neg_log_le_Q`, `continuousOn_Q`, `strictAntiOn_Q`, `tendsto_Q_atTop`, `tendsto_Q_one`,
`continuousOn_integrand`, `integrableOn_integrand` and `neg_log_le_inv` directly.

The source uses these functions at prices `p > 1`. The formulas here are total functions on `ℝ`,
with real division and logarithm: division by zero gives `0`, `log 0 = 0`, and `log x = ln |x|`
for `x ≠ 0`. At `x = 1` this gives `Rgap 1 = 0` although `Rgap x → ∞` as `x → 1⁺`, and `Rgap` is
not differentiable at `1`. The pricing statements below are for `x > 1`; at other real points the
expressions are just real functions (for instance `Rgap` is odd and `dRgap` even), not prices.
-/

open MeasureTheory Set Filter Real Topology

namespace MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap

export MathlibExt.GameTheory.MechanismDesign.AnonymousPricingConstant
  (Q cStar integrand)

/-- The function `R(x) = -x log(1 - x⁻²)` of Jin, Lu, Tang and Xiao. For `x > 1` it is positive,
strictly decreasing, tends to `∞` at `1⁺` and to `0` at `∞` (`Rgap_pos`, `strictAntiOn_Rgap`,
`tendsto_Rgap_nhdsGT_one`, `tendsto_Rgap_atTop`). It is the library's `R` at every real number
(`Rgap_eq_R`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Section 3.2 (the relaxed constraint (C3.2)) and Fact 1. -/
noncomputable def Rgap (x : ℝ) : ℝ := -x * log (1 - (x ^ 2)⁻¹)

/-- The expression `-log(1 - x⁻²) - 2/(x² - 1)`. For `x > 1` it is the derivative of `Rgap`
(`hasDerivAt_Rgap`) and is negative (`dRgap_neg`); `dRgap x / x` is then the derivative of `Q`
(`hasDerivAt_Qgap`). It is a total function and is not a derivative everywhere: at `x = 1`, where
`Rgap` is not continuous, the formula gives `0`. It is the library's `RDeriv` at every real number
(`dRgap_eq_RDeriv`).

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, part 1 (Appendix A.1). -/
noncomputable def dRgap (x : ℝ) : ℝ := -log (1 - (x ^ 2)⁻¹) - 2 / (x ^ 2 - 1)

section Bridge

/-- **`Rgap` is the library's `R`.** `-x log(1 - x⁻²) = x log(x²/(x² - 1))` at every real `x`.
This is an identity of total real expressions, with division by zero giving `0`, `log 0 = 0` and
`log x = ln |x|` for `x ≠ 0`: at `x = 0` and `x² = 1` both sides are `0`, and for `0 < |x| < 1`
both logarithms are of negative numbers.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, writes `R(p) = -p ln(1 - p⁻²)` and uses it for `p ∈ (1, ∞)`;
Y. Jin, P. Lu, Q. Qi, Z. G. Tang and T. Xiao, "Tight approximation ratio of anonymous pricing",
arXiv:1811.00763, Program (P1), constraint (C2), writes the same function as
`p ln(p²/(p² - 1))` for `p ∈ (1, ∞)`. The extension to all real `x` is not in either source. -/
theorem Rgap_eq_R : Rgap = AnonymousPricingConstant.R := by
  funext x
  by_cases hx : x = 0
  · simp [Rgap, AnonymousPricingConstant.R, hx]
  · have h : 1 - (x ^ 2)⁻¹ = (x ^ 2 / (x ^ 2 - 1))⁻¹ := by
      rw [inv_div]; field_simp
    simp only [Rgap, AnonymousPricingConstant.R, h, Real.log_inv]; ring

/-- **`dRgap` is the library's `RDeriv`.** `-log(1 - x⁻²) - 2/(x² - 1) =
log(x²/(x² - 1)) - 2/(x² - 1)` at every real `x`. This is an identity of total real expressions,
with division by zero giving `0`, `log 0 = 0` and `log x = ln |x|` for `x ≠ 0`: at `x = 0` both
sides are `2`, and at `x² = 1` both are `0`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, part 1 (Appendix A.1): `R'(p) = p Q'(p) < 0` for `p ∈ (1, ∞)`. The
source states the derivative only on that interval; the all-real identity of the two expressions
is not in the source. -/
theorem dRgap_eq_RDeriv : dRgap = AnonymousPricingConstant.RDeriv := by
  funext x
  by_cases hx : x = 0
  · simp [dRgap, AnonymousPricingConstant.RDeriv, hx]
  · have h : 1 - (x ^ 2)⁻¹ = (x ^ 2 / (x ^ 2 - 1))⁻¹ := by
      rw [inv_div]; field_simp
    simp only [dRgap, AnonymousPricingConstant.RDeriv, h, Real.log_inv]; ring

end Bridge

section Elementary

lemma inv_sq_pos {x : ℝ} (hx : 1 < x) : 0 < (x ^ 2)⁻¹ :=
  (AnonymousPricingConstant.inv_sq_mem hx).1

lemma inv_sq_lt_one {x : ℝ} (hx : 1 < x) : (x ^ 2)⁻¹ < 1 :=
  (AnonymousPricingConstant.inv_sq_mem hx).2

lemma one_sub_inv_sq_pos {x : ℝ} (hx : 1 < x) : 0 < 1 - (x ^ 2)⁻¹ := by
  linarith [inv_sq_lt_one hx]

/-- **Upper bound for `-log(1 - u)`.** `-log(1 - u) ≤ u / (1 - u)` for every `u < 1`, from
`log t ≤ t - 1` at `t = 1/(1 - u)`; with `u = x⁻²` it is the bound `-log(1 - x⁻²) ≤ 1/(x² - 1)`
used for the limit of `R` at `∞`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, part 2 (Appendix A.1, claim (c): `ln(1 + x) ≤ x` for `x ≥ 0`). With
`x = u/(1 - u)` the source's claim gives this bound for `0 ≤ u < 1`; the statement here holds for
every `u < 1`. -/
lemma neg_log_one_sub_le {u : ℝ} (hu1 : u < 1) : -log (1 - u) ≤ u / (1 - u) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - u) by
    apply div_pos one_pos; linarith)
  rw [one_div, Real.log_inv] at h
  have : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp; ring
  linarith

/-- **Lower bound for `-log(1 - u)`.** `u ≤ -log(1 - u)` for every `u < 1`, from `log t ≤ t - 1`
at `t = 1 - u`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Appendix A.2 (`ln(1 - z) ≤ -z` for `z ∈ (0, 1)`). -/
lemma le_neg_log_one_sub {u : ℝ} (hu1 : u < 1) : u ≤ -log (1 - u) := by
  have h := Real.log_le_sub_one_of_pos (show 0 < 1 - u by linarith)
  linarith

lemma neg_log_one_sub_inv_sq_pos {x : ℝ} (hx : 1 < x) : 0 < -log (1 - (x ^ 2)⁻¹) := by
  linarith [le_neg_log_one_sub (inv_sq_lt_one hx), inv_sq_pos hx]

lemma Rgap_pos {x : ℝ} (hx : 1 < x) : 0 < Rgap x := by
  rw [Rgap_eq_R]; exact AnonymousPricingConstant.R_pos hx

lemma Qgap_le {x : ℝ} (hx : 1 < x) : Q x ≤ -log (1 - (x ^ 2)⁻¹) :=
  (AnonymousPricingConstant.Q_lt_neg_log hx).le

-- `dRgap x / x` is the library's `QDeriv x` for `x > 1`.
lemma dRgap_div_eq_QDeriv {x : ℝ} (hx : 1 < x) :
    dRgap x / x = AnonymousPricingConstant.QDeriv x := by
  rw [AnonymousPricingConstant.QDeriv_eq_RDeriv_div hx, dRgap_eq_RDeriv]

lemma dRgap_neg {x : ℝ} (hx : 1 < x) : dRgap x < 0 := by
  have h := (AnonymousPricingConstant.R_deriv_lt_Q_deriv hx)
  have hx0 : x ≠ 0 := by positivity
  have e : dRgap x = x * AnonymousPricingConstant.QDeriv x := by
    rw [← dRgap_div_eq_QDeriv hx, mul_div_cancel₀ _ hx0]
  rw [e]; linarith [h.1, h.2]

end Elementary

section Derivatives

/-- **Fact 1, part 1: `R' = dRgap`.** For `x > 1`, `Rgap` has derivative `dRgap x` at `x`; it is
negative there (`dRgap_neg`). At `x = 1` `Rgap` is not differentiable.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, part 1 (Appendix A.1). -/
theorem hasDerivAt_Rgap {x : ℝ} (hx : 1 < x) : HasDerivAt Rgap (dRgap x) x := by
  rw [Rgap_eq_R, dRgap_eq_RDeriv]; exact AnonymousPricingConstant.hasDerivAt_R' hx

/-- **Fact 1, part 1: `Q' = R'/x`.** For `x > 1`, `Q` has derivative `dRgap x / x` at `x`, so
`R'(x) = x Q'(x) < 0` on `(1, ∞)`.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, part 1 (Appendix A.1). -/
theorem hasDerivAt_Qgap {x : ℝ} (hx : 1 < x) : HasDerivAt Q (dRgap x / x) x := by
  rw [dRgap_div_eq_QDeriv hx]; exact AnonymousPricingConstant.hasDerivAt_Q hx

theorem dRgap_div_neg {x : ℝ} (hx : 1 < x) : dRgap x / x < 0 :=
  div_neg_of_neg_of_pos (dRgap_neg hx) (by linarith)

lemma continuousOn_Rgap : ContinuousOn Rgap (Ioi 1) := by
  rw [Rgap_eq_R]; exact AnonymousPricingConstant.continuousOn_R

theorem strictAntiOn_Rgap : StrictAntiOn Rgap (Ioi 1) := by
  rw [Rgap_eq_R]; exact AnonymousPricingConstant.strictAntiOn_R

end Derivatives

section Limits

lemma tendsto_Rgap_atTop : Tendsto Rgap atTop (𝓝 0) := by
  rw [Rgap_eq_R]; exact AnonymousPricingConstant.tendsto_R_atTop

lemma tendsto_Rgap_nhdsGT_one : Tendsto Rgap (𝓝[>] 1) atTop := by
  rw [Rgap_eq_R]; exact AnonymousPricingConstant.tendsto_R_one

/-- **Every positive level of `R` is attained on `(1, ∞)`.** For every `w > 0` there is `y > 1`
with `Rgap y = w`; by `strictAntiOn_Rgap` it is unique. This is the step `R(vₖ) = R(vₖ₋₁) + Δ` of
the worst-case construction, an analytic fact about `R`, not a pricing statement.

Source: Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms",
arXiv:1804.00480v2, Fact 1, part 2, with the intermediate value theorem. -/
theorem exists_Rgap_eq {w : ℝ} (hw : 0 < w) : ∃ y, 1 < y ∧ Rgap y = w := by
  obtain ⟨y, hy, hyw⟩ := AnonymousPricingConstant.exists_R_eq hw
  exact ⟨y, hy, by rw [Rgap_eq_R]; exact hyw⟩

end Limits

end MathlibExt.GameTheory.MechanismDesign.SequentialAnonymousGap
