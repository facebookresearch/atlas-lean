/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# A product inequality from log-convexity of the Gamma function

For `a, b ≥ 0` and `z > a + b - 1`, `Γ(z - a + 1) Γ(z - b + 1) ≤ Γ(z + 1) Γ(z - a - b + 1)` (a consequence
of the log-convexity of `Γ` on `(0, ∞)`).

## Main declarations

* `Real.Gamma_mul_Gamma_le_Gamma_mul_Gamma_of_nonneg`
-/

@[expose] public section

open Real Set

namespace Real

/-- For `0 ≤ a`, `0 ≤ b` and `a + b - 1 < z`,
`Γ(z - a + 1) Γ(z - b + 1) ≤ Γ(z + 1) Γ(z - a - b + 1)`. -/
theorem Gamma_mul_Gamma_le_Gamma_mul_Gamma_of_nonneg (a b z : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a + b - 1 < z) :
    Real.Gamma (z - a + 1) * Real.Gamma (z - b + 1) ≤
    Real.Gamma (z + 1) * Real.Gamma (z - a - b + 1) := by
  by_cases hab : a + b = 0
  · have ha0 : a = 0 := by linarith [add_nonneg ha hb]
    have hb0 : b = 0 := by linarith [add_nonneg ha hb]
    subst ha0; subst hb0
    simp
  have hab_pos : 0 < a + b := by
    rcases (lt_or_eq_of_le (add_nonneg ha hb)) with h | h
    · linarith
    · exact absurd h.symm hab
  have hzab1 : 0 < z - a - b + 1 := by linarith
  have hza1 : 0 < z - a + 1 := by linarith
  have hzb1 : 0 < z - b + 1 := by linarith
  have hz1 : 0 < z + 1 := by linarith
  have hGzab1 := Gamma_pos_of_pos hzab1
  have hGza1 := Gamma_pos_of_pos hza1
  have hGzb1 := Gamma_pos_of_pos hzb1
  have hGz1 := Gamma_pos_of_pos hz1
  rw [← log_le_log_iff (mul_pos hGza1 hGzb1) (mul_pos hGz1 hGzab1)]
  rw [log_mul hGza1.ne' hGzb1.ne', log_mul hGz1.ne' hGzab1.ne']
  have hconv := convexOn_log_Gamma
  have hab_ne : (a + b) ≠ 0 := hab_pos.ne'
  have htab : b / (a + b) + a / (a + b) = 1 := by
    rw [← add_div]; rw [add_comm]; exact div_self hab_ne
  have htba : a / (a + b) + b / (a + b) = 1 := by
    rw [← add_div]; exact div_self hab_ne
  have hta : 0 ≤ a / (a + b) := div_nonneg ha hab_pos.le
  have htb : 0 ≤ b / (a + b) := div_nonneg hb hab_pos.le
  have heq1 : z - a + 1 = b / (a + b) * (z + 1) + a / (a + b) * (z - a - b + 1) := by
    field_simp; ring
  have heq2 : z - b + 1 = a / (a + b) * (z + 1) + b / (a + b) * (z - a - b + 1) := by
    field_simp; ring
  have hmem1 : z + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hz1
  have hmem2 : z - a - b + 1 ∈ Ioi (0 : ℝ) := mem_Ioi.mpr hzab1
  have ineq1 := hconv.2 hmem1 hmem2 htb hta htab
  simp only [Function.comp_apply, smul_eq_mul] at ineq1
  rw [← heq1] at ineq1
  have ineq2 := hconv.2 hmem1 hmem2 hta htb htba
  simp only [Function.comp_apply, smul_eq_mul] at ineq2
  rw [← heq2] at ineq2
  have sum_ineq : log (Gamma (z - a + 1)) + log (Gamma (z - b + 1)) ≤
      (b / (a + b) + a / (a + b)) * log (Gamma (z + 1)) +
      (a / (a + b) + b / (a + b)) * log (Gamma (z - a - b + 1)) := by
    have := add_le_add ineq1 ineq2
    linarith [mul_comm (b / (a + b)) (log (Gamma (z + 1))),
              mul_comm (a / (a + b)) (log (Gamma (z + 1))),
              mul_comm (a / (a + b)) (log (Gamma (z - a - b + 1))),
              mul_comm (b / (a + b)) (log (Gamma (z - a - b + 1)))]
  rw [htab, htba, one_mul, one_mul] at sum_ineq
  linarith

end Real
