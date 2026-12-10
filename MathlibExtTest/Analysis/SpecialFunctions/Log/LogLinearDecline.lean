/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.SpecialFunctions.Log.LogLinearDecline

/-! # Tests for `MathlibExt.Analysis.SpecialFunctions.Log.LogLinearDecline` -/

namespace MathlibExtTest.LogLinearDecline

open MeasureTheory ProbabilityTheory Real Set
open MathlibExt.Biology.Biophysics.CompartmentKinetics (halfLife)

/-- Non-vacuity: `P t = 100 e^{-(t - 1)}` declines log-linearly with `c = log 100`, `k = 1` and
`t_lag = 1`, so it halves from `t = 2` exactly at `2 + log 2`. -/
example (t' : ℝ) (ht' : 1 ≤ t') :
    100 * exp (-(t' - 1)) = 100 * exp (-(2 - 1)) / 2 ↔ t' = 2 + log 2 := by
  have h := halfLife_of_log_linear_decline (P := fun t ↦ 100 * exp (-(t - 1))) (c := log 100)
    (k := 1) (tlag := 1) (fun t _ ↦ by positivity) zero_le_one one_pos fun t _ ↦ by
      rw [log_mul (by norm_num) (exp_pos _).ne', log_exp]
      ring
  simpa [halfLife] using h.1 2 t' (by norm_num) ht'

/-- The base-10 slope: `P t = e^{-3 t log 10} = 10^{-3t}` has slope `-3` on the base-10 scale
and `k = 3 log 10`, so its half-life is `log₁₀ 2 / 3`. -/
example : halfLife (3 * log 10) = logb 10 2 / 3 := by
  have hl : ∀ t : ℝ, log (exp (-(3 * log 10) * t)) = 0 - 3 * log 10 * (t - 0) := by
    intro t
    rw [log_exp]
    ring
  have h := halfLife_of_log_linear_decline (P := fun t ↦ exp (-(3 * log 10) * t)) (c := 0)
    (k := 3 * log 10) (tlag := 0) (fun t _ ↦ exp_pos _) le_rfl
    (mul_pos three_pos (log_pos (by norm_num))) fun t _ ↦ hl t
  refine (h.2.1 0 3 three_pos fun t _ ↦ ?_).2
  have hl10 : log 10 ≠ 0 := (log_pos (by norm_num : (1 : ℝ) < 10)).ne'
  rw [logb, hl]
  field_simp
  ring

/-- The clearance time: under `P t = e^{-t}`, from `P 0 = 1` to the detection limit `e^{-3}`
it is `t_{1/2} log₂ (1 / e^{-3}) = 3`, and the density is `e^{-3}` exactly at `t = 3`. -/
example :
    halfLife 1 * logb 2 (exp (-0) / exp (-3)) = 3 ∧
      ∀ t' : ℝ, 0 ≤ t' → (exp (-t') = exp (-3) ↔ t' = 3) := by
  have h := halfLife_of_log_linear_decline (P := fun t ↦ exp (-t)) (c := 0) (k := 1) (tlag := 0)
    (fun t _ ↦ exp_pos _) le_rfl one_pos fun t _ ↦ by rw [log_exp]; ring
  have h3 : halfLife 1 * logb 2 (exp (-0) / exp (-3)) = 3 := by
    rw [halfLife, logb, neg_zero, exp_zero, one_div, ← exp_neg, neg_neg, log_exp, div_one]
    field_simp
  have hlt : exp (-3) < exp (-0) := exp_lt_exp.2 (by norm_num)
  refine ⟨h3, fun t' ht' ↦ ?_⟩
  have := (h.2.2.1 0 le_rfl (exp (-3)) (exp_pos _) hlt).2 t' ht'
  rwa [h3, zero_add] at this

/-- The clearance time depends on the initial density: with `k = 1` and the detection limit `1`,
it is shorter from `P₀ = 4` than from `P₀ = 8`. -/
example : halfLife 1 * logb 2 (4 / 1) < halfLife 1 * logb 2 (8 / 1) := by
  have h := halfLife_of_log_linear_decline (P := fun t ↦ exp (-t)) (c := 0) (k := 1) (tlag := 0)
    (fun t _ ↦ exp_pos _) le_rfl one_pos fun t _ ↦ by rw [log_exp]; ring
  exact h.2.2.2.1 1 one_pos (by norm_num : (1 : ℝ) < 4) (by norm_num : (1 : ℝ) < 8) (by norm_num)

/-- Non-vacuity of the geometric mean: for the log-normal law `ν`, the image of a Gaussian law of
mean `μ` and variance `v` under `exp`, the geometric mean `exp ∫ log x dν` is `e^μ`. -/
example (μ : ℝ) (v : NNReal) :
    exp (∫ x, log x ∂(gaussianReal μ v).map exp) = exp μ := by
  have h := halfLife_of_log_linear_decline (P := fun t ↦ exp (-t)) (c := 0) (k := 1) (tlag := 0)
    (fun t _ ↦ exp_pos _) le_rfl one_pos fun t _ ↦ by rw [log_exp]; ring
  refine h.2.2.2.2 _ μ v ?_
  rw [Measure.map_map measurable_log measurable_exp]
  simp [Function.comp_def, log_exp]

end MathlibExtTest.LogLinearDecline
