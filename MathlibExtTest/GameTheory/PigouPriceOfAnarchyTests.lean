/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.PigouPriceOfAnarchy
import Mathlib.Tactic.FinCases

/-!
# Tests for the Pigou bound of the price of anarchy

* In Pigou's network, with the latencies `1` and `x`, the bound for affine latencies applies, and
  it is attained: the Wardrop flow costs `1`, which is `4/3` times the cost `3/4` of the optimal
  flow.
* The Pigou bound of the quadratic polynomials with nonnegative coefficients is
  `3 √3 / (3 √3 - 2)`, as in Table 1 of Roughgarden's lecture notes.
-/

namespace MathlibExtTest.GameTheory.PigouPriceOfAnarchyTests

open MathlibExt.GameTheory MathlibExt.GameTheory.SelfishRouting MathlibExt.GameTheory.Pigou
open scoped NNReal ENNReal

/-- The constant latency `1`. -/
noncomputable def constOne : Latency where
  toFun _ := 1
  monotone' _ _ _ := le_rfl
  continuous_toFun := continuous_const

/-- The identity latency `x ↦ x`. -/
noncomputable def identity : Latency where
  toFun x := x
  monotone' _ _ h := h
  continuous_toFun := continuous_id

theorem constOne_mem : constOne ∈ polynomials 1 :=
  ⟨fun i ↦ if i = 0 then 1 else 0, fun x ↦ by
    change (1 : ℝ≥0) = _
    simp⟩

theorem identity_mem : identity ∈ polynomials 1 :=
  ⟨fun i ↦ if i = 1 then 1 else 0, fun x ↦ by
    change x = _
    simp⟩

/-- The latencies of Pigou's network are affine. -/
theorem pigou_latency_mem :
    ∀ e, ∃ c ∈ polynomials 1, ∀ x : ℝ≥0, pigou.latency e x = c x := by
  intro e
  fin_cases e
  · refine ⟨constOne, constOne_mem, fun x ↦ ?_⟩
    change (if (0 : Fin 2) = 0 then (1 : ℝ) else (x : ℝ)) = ((1 : ℝ≥0) : ℝ)
    simp
  · refine ⟨identity, identity_mem, fun x ↦ ?_⟩
    change (if (1 : Fin 2) = 0 then (1 : ℝ) else (x : ℝ)) = (x : ℝ)
    simp

-- The Pigou bound applies to Pigou's network: `C(f) ≤ (4/3) C(f*)`.
example : ENNReal.ofReal (pigou.cost pigouWardrop) ≤
    4 / 3 * ENNReal.ofReal (pigou.cost pigouOptimal) := by
  rw [← bound_polynomials_one]
  exact pigou_isWardrop.ofReal_cost_le_bound_mul pigou_latency_mem pigou_isFeasible_wardrop
    pigou_isFeasible_optimal

-- The bound is attained in Pigou's network: `1 = (4/3) (3/4)`.
example : ENNReal.ofReal (pigou.cost pigouWardrop) =
    4 / 3 * ENNReal.ofReal (pigou.cost pigouOptimal) := by
  rw [pigou_cost_wardrop, pigou_cost_optimal,
    show (4 / 3 : ℝ≥0∞) = ENNReal.ofReal (4 / 3) by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  norm_num

-- The Pigou bound of the quadratic polynomials is `3 √3 / (3 √3 - 2)`.
example : bound (polynomials 2) = ENNReal.ofReal (3 * √3 / (3 * √3 - 2)) := by
  rw [bound_polynomials (by norm_num)]
  congr 1
  have h3 : (0 : ℝ) < √3 := by positivity
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hpow : ((2 : ℕ) + 1 : ℝ) ^ (-(((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) = (3 * √3)⁻¹ := by
    rw [show (-(((2 : ℕ) : ℝ) + 1) / ((2 : ℕ) : ℝ)) = -(1 + 1 / 2) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    norm_num
  rw [hpow]
  set a := 3 * √3 with ha_def
  have ha : a ≠ 0 := by positivity
  have ha2 : a - 2 ≠ 0 := by nlinarith
  rw [show 1 - ((2 : ℕ) : ℝ) * a⁻¹ = (a - 2) / a by field_simp; ring, inv_div]

end MathlibExtTest.GameTheory.PigouPriceOfAnarchyTests
