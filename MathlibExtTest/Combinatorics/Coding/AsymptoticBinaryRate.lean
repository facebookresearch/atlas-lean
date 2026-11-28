/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! # Tests for the asymptotic binary code rate -/

open Filter MathlibExt.Combinatorics.Coding.AsymptoticBinaryRate

-- Kernel computation of the finite maxima, without the optimality or bounds theorems.
example : codeNumber 0 0 = 1 := by decide
example : codeNumber 0 1 = 1 := by decide
example : codeNumber 2 0 = 4 := by decide
example : codeNumber 3 3 = 2 := by decide
example : codeNumber 3 4 = 1 := by decide

-- At this nonintegral relative distance, using a floor would give 8 rather than 4.
example : codeNumber 3 (Nat.ceil ((2 / 5 : ℝ) * 3)) = 4 := by
  have h : Nat.ceil ((2 / 5 : ℝ) * 3) = 2 := by
    apply le_antisymm (Nat.ceil_le.mpr (by norm_num))
    exact Nat.succ_le_of_lt (Nat.lt_ceil.mpr (by norm_num))
  rw [h]
  decide

-- With no distance constraint the full cube is feasible at every length.
private theorem codeNumber_zero_distance (n : ℕ) : codeNumber n 0 = 2 ^ n := by
  refine le_antisymm (codeNumber_bounds n 0).2 ?_
  apply (isGreatest_codeNumber n 0).2
  refine ⟨Finset.univ, fun _ _ _ _ _ ↦ Nat.zero_le _, ?_⟩
  simp

-- Client: the unrestricted rate is one. The positive-length expression never divides by zero.
example : binaryRate 0 = 1 := by
  rw [binaryRate_eq_limsup_succ]
  have h (n : ℕ) :
      Real.logb 2 (codeNumber (n + 1) (Nat.ceil (0 * ((n + 1 : ℕ) : ℝ))) : ℝ) /
        ((n + 1 : ℕ) : ℝ) = 1 := by
    simp only [zero_mul, Nat.ceil_zero, codeNumber_zero_distance, Nat.cast_pow, Nat.cast_ofNat,
      Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    exact div_self (by positivity)
  calc
    _ = limsup (fun _ : ℕ ↦ (1 : ℝ)) atTop := limsup_congr (Eventually.of_forall h)
    _ = 1 := limsup_const 1

-- At the comparison endpoints the formula gives the entropy of a fair and a deterministic bit.
example : classicalRate 0 = 1 := by
  calc classicalRate 0 = Real.binEntropy (1 / 2 - Real.sqrt (0 * (1 - 0))) / Real.log 2 := rfl
    _ = 1 := by
      simp only [zero_mul, Real.sqrt_zero, sub_zero, one_div, Real.binEntropy_two_inv]
      exact div_self (Real.log_pos (by norm_num)).ne'

example : classicalRate (1 / 2) = 0 := by
  rw [classicalRate_eq_logb]
  have h : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  simp only [h, sub_self, Real.logb_zero, Real.logb_one, neg_zero, sub_zero, mul_zero]

-- Interior comparison: the square root at δ = 1/5 is 2/5, so the entropy argument is 1/10.
example : classicalRate (1 / 5) =
    -((1 / 10) * Real.logb 2 (1 / 10)) - (9 / 10) * Real.logb 2 (9 / 10) := by
  rw [classicalRate_eq_logb]
  have hu : 1 / 2 - Real.sqrt ((1 / 5 : ℝ) * (1 - 1 / 5)) = 1 / 10 := by
    rw [show (1 / 5 : ℝ) * (1 - 1 / 5) = (2 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : 0 ≤ (2 / 5 : ℝ))]
    norm_num
  simp only [hu, show 1 - (1 / 10 : ℝ) = 9 / 10 by norm_num]
