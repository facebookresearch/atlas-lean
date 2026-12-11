/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.OptimisticHedgeFixedPoint
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! Import-client tests for `MathlibExt.GameTheory.OptimisticHedgeFixedPoint`. -/

namespace MathlibExtTest.OptimisticHedgeFixedPoint

open MathlibExt.GameTheory.OptimisticHedge
open MathlibExt.GameTheory.OptimisticHedge.Examples
open Real

/-- Rock-paper-scissors as a loss matrix for the row player. -/
def rps : Fin 3 → Fin 3 → ℝ := ![![0, 1, -1], ![-1, 0, 1], ![1, -1, 0]]

noncomputable def third : Fin 3 → ℝ := fun _ => 1 / 3

theorem rps_equalizing : Equalizing rps (third, third) := by
  refine ⟨fun _ => by norm_num [third], fun _ => by norm_num [third], ?_, ?_, ⟨0, fun i => ?_⟩,
    ⟨0, fun j => ?_⟩⟩
  · simp [third]
  · simp [third]
  · fin_cases i <;> simp [rowLoss, rps, third, Fin.sum_univ_three]
  · fin_cases j <;> simp [colGain, rps, third, Fin.sum_univ_three]

/-- Three actions: uniform rock-paper-scissors is fixed, gap `0`, at time `1000`, `η = 5`. -/
example : omwu rps 5 (third, third) 1000 = (third, third) ∧
    dualityGap rps (omwu rps 5 (third, third) 1000) = 0 :=
  ⟨omwu_of_equalizing rps_equalizing 5 1000, dualityGap_omwu_of_equalizing rps_equalizing 5 1000⟩

/-- The non-uniform pennies start is not fixed and has positive gap. -/
example : (omwu pennies (1 / 10) (half, twoThirds) 1).1 0 ≠ 1 / 2 ∧
    0 < dualityGap pennies (half, twoThirds) :=
  ⟨(pennies_moves_row (by norm_num)).ne, by rw [dualityGap_pennies_half_twoThirds]; norm_num⟩

/-- The second step uses the lag: it is the step from `w₁` with previous profile `w₀`. -/
example (η : ℝ) : omwu pennies η (twoThirds, half) 2 =
    omwuStep pennies η (omwuStep pennies η (twoThirds, half) (twoThirds, half)) (twoThirds, half) :=
  omwu_succ_succ _ _ _ 0

/-- Gap nonnegativity at a non-equilibrium profile. -/
example : 0 ≤ dualityGap pennies (twoThirds, half) :=
  dualityGap_nonneg _ (fun i => by fin_cases i <;> norm_num [twoThirds])
    (fun _ => by norm_num [half]) (by simp [twoThirds]; norm_num) (by simp [half])

/-! An independent numerical check of the optimistic lag. Matching pennies from
`p₀ = q₀ = (2/3, 1/3)` with `η = 3 log 2`: the column player's first coordinate is `8/9` after one
step and `1/9` after two. Plain multiplicative weights at the second step would give `2/3`. -/

theorem rowLoss_twoThirds : rowLoss pennies twoThirds = ![1 / 3, -(1 / 3)] := by
  funext i; fin_cases i <;> simp [rowLoss, pennies, twoThirds, Fin.sum_univ_two] <;> norm_num

theorem colGain_twoThirds : colGain pennies twoThirds = ![1 / 3, -(1 / 3)] := by
  funext j; fin_cases j <;> simp [colGain, pennies, twoThirds, Fin.sum_univ_two] <;> norm_num

theorem colGain_oneThird : colGain pennies ![1 / 3, 2 / 3] = ![-(1 / 3), 1 / 3] := by
  funext j; fin_cases j <;> simp [colGain, pennies, Fin.sum_univ_two] <;> norm_num

theorem exp_log_two_mul (c : ℝ) (k : ℤ) (hc : 3 * log 2 * c = k * log 2) :
    exp (3 * log 2 * c) = (2 : ℝ) ^ k := by
  rw [hc, ← Real.log_zpow, exp_log (zpow_pos two_pos k)]

theorem omwu_one_lag :
    omwu pennies (3 * log 2) (twoThirds, twoThirds) 1 = (![1 / 3, 2 / 3], ![8 / 9, 1 / 9]) := by
  rw [omwu_one]
  have eA : exp (3 * log 2 * (2 * (1 / 3) - 1 / 3)) = 2 := by
    rw [exp_log_two_mul _ 1 (by ring)]; norm_num
  have eB : exp (3 * log 2 * (2 * -(1 / 3) - -(1 / 3))) = 2⁻¹ := by
    rw [exp_log_two_mul _ (-1) (by ring)]; norm_num
  simp only [omwuStep, rowLoss_twoThirds, colGain_twoThirds]
  ext i <;> fin_cases i <;>
    simp only [expWeight, twoThirds, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Fin.zero_eta, Fin.mk_one, Fin.isValue, neg_mul, exp_neg, eA, eB] <;> norm_num

/-- The second step uses the previous payoff vector: the column's first coordinate is `1/9`. -/
example : (omwu pennies (3 * log 2) (twoThirds, twoThirds) 2).2 0 = 1 / 9 := by
  rw [omwu_succ_succ, omwu_one_lag, omwu_zero]
  have e5 : exp (3 * log 2 * (2 * -(1 / 3) - 1 / 3)) = 8⁻¹ := by
    rw [exp_log_two_mul _ (-3) (by ring)]; norm_num
  have e6 : exp (3 * log 2 * (2 * (1 / 3) - -(1 / 3))) = 8 := by
    rw [exp_log_two_mul _ 3 (by ring)]; norm_num
  simp only [omwuStep, expWeight, colGain_oneThird, colGain_twoThirds, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, e5, e6]
  norm_num

/-- Plain multiplicative weights from the same first step would give `2/3` instead. -/
example : expWeight ![8 / 9, 1 / 9] (fun j => 3 * log 2 * colGain pennies ![1 / 3, 2 / 3] j) 0 =
    2 / 3 := by
  have e7 : exp (3 * log 2 * -(1 / 3)) = 2⁻¹ := by
    rw [exp_log_two_mul _ (-1) (by ring)]; norm_num
  have e8 : exp (3 * log 2 * (1 / 3)) = 2 := by
    rw [exp_log_two_mul _ 1 (by ring)]; norm_num
  simp only [expWeight, colGain_oneThird, Fin.sum_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, e7, e8]
  norm_num

/-- The loss and payoff vectors agree with Mathlib's matrix products on matching pennies. -/
example : Matrix.mulVec (Matrix.of pennies) twoThirds = ![1 / 3, -(1 / 3)] := by
  rw [← rowLoss_eq_mulVec, rowLoss_twoThirds]

example : Matrix.vecMul twoThirds (Matrix.of pennies) = ![1 / 3, -(1 / 3)] := by
  rw [← colGain_eq_vecMul, colGain_twoThirds]

end MathlibExtTest.OptimisticHedgeFixedPoint
