/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalSineSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! # Tests for the reciprocal sine bounds -/

namespace MathlibExtTest.ReciprocalSineSum

open Finset MetaMathlibExt

-- The smallest prime and interval allowed by the hypotheses.
example :
    1 / |Real.sin (Real.pi / 3)| <
      (3 / Real.pi) * (Real.eulerMascheroniConstant + 1 / 2) + 3 / (4 * Real.pi) := by
  have h := sum_one_div_abs_sin_lt 3 (by decide) 1 (by decide) 1 (by decide) (by norm_num)
  norm_num [Icc_self] at h ⊢
  convert h using 1
  ring

-- A negative multiplier permutes the three least absolute representatives
-- at the largest admissible length for the prime 7.
example :
    ∑ h ∈ Icc (1 : ℕ) 3, 1 / |Real.sin (Real.pi * (-2) * (h : ℝ) / 7)| <
      (7 / Real.pi) * (Real.log 3 + Real.eulerMascheroniConstant + 1 / 6) +
        21 / (10 * Real.pi) := by
  have h := sum_one_div_abs_sin_lt 7 (by decide) (-2) (by decide) 3 (by decide) (by norm_num)
  norm_num at h ⊢
  convert h using 1
  ring

-- At `p = 7`, `a = 1` and `B = 2` the hypotheses hold and the bound applies.
example : ∑ h ∈ Icc (1 : ℕ) 2, min (2 : ℝ) (1 / |Real.sin (Real.pi * 1 * h / 7)|) <
    (7 / Real.pi) * (Real.log (Real.pi * 2 ^ 2 / 7) + 1 + Real.pi * 2 / 7) +
      7 * 2 * (2 + 1) / (Real.pi * ((7 : ℝ) ^ 2 - (2 : ℝ) ^ 2)) := by
  have hp : Nat.Prime 7 := by decide
  have ha : ¬ ((7 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
  have hB₁ : Real.sqrt (((7 : ℕ) : ℝ) / Real.pi) < (((2 : ℕ) : ℝ)) := by
    norm_num only [Nat.cast_ofNat]
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hB₂ : (((2 : ℕ) : ℝ)) < (((7 : ℕ) : ℝ)) / 2 := by norm_num
  have h := MetaMathlibExt.sum_min_one_div_abs_sin_lt 7 hp 1 ha 2 hB₁ hB₂
  simpa using h

-- At `p = 5`, `a = 1` and `B = 2` the hypotheses hold and the bound applies.
example : ∑ h ∈ Icc (1 : ℕ) 2, min (2 : ℝ) (1 / |Real.sin (Real.pi * 1 * h / 5)|) <
    (5 / Real.pi) * (Real.log (Real.pi * 2 ^ 2 / 5) + 1 + Real.pi * 2 / 5) +
      5 * 2 * (2 + 1) / (Real.pi * ((5 : ℝ) ^ 2 - (2 : ℝ) ^ 2)) := by
  have hp : Nat.Prime 5 := by decide
  have ha : ¬ ((5 : ℕ) : ℤ) ∣ (1 : ℤ) := by decide
  have hB₁ : Real.sqrt (((5 : ℕ) : ℝ) / Real.pi) < (((2 : ℕ) : ℝ)) := by
    norm_num only [Nat.cast_ofNat]
    rw [Real.sqrt_lt' (by norm_num), div_lt_iff₀ Real.pi_pos]
    have h2 : (2 : ℝ) ^ 2 = 4 := by norm_num
    rw [h2]
    have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
    linarith
  have hB₂ : (((2 : ℕ) : ℝ)) < (((5 : ℕ) : ℝ)) / 2 := by norm_num
  have h := MetaMathlibExt.sum_min_one_div_abs_sin_lt 5 hp 1 ha 2 hB₁ hB₂
  simpa using h

open Complex

-- Each of the three phases has norm one, so the squared norm is at most 9.
-- Both estimates at p = 7 and B = 3 exceed 9, without using Proposition 6.1.
example :
    ‖∑ x ∈ Icc (1 : ℕ) 3, exp (2 * Real.pi * I * ((x : ℤ) ^ 2 - x + 2 : ℤ) / 7)‖ ^ 2 ≤
      min (14 / Real.pi * Real.log (9 / 7) + 1.366 * 7 + 9 + 168 / (40 * Real.pi))
        (14 / Real.pi * Real.log 3 + 0.368 * 7 + 3 + 7 / (3 * Real.pi) +
          168 / (40 * Real.pi)) := by
  let f (x : ℕ) : ℂ := exp (2 * Real.pi * I * ((x : ℤ) ^ 2 - x + 2 : ℤ) / 7)
  have hf (x : ℕ) : ‖f x‖ = 1 := by
    let θ : ℝ := 2 * Real.pi * (((x : ℤ) ^ 2 - x + 2 : ℤ) : ℝ) / 7
    have he : f x = exp (I * (θ : ℂ)) := by
      dsimp only [f, θ]
      congr 1
      push_cast
      ring
    rw [he, Complex.norm_exp_I_mul_ofReal]
  have hsum : ‖∑ x ∈ Icc (1 : ℕ) 3, f x‖ ≤ 3 := by
    calc
      _ ≤ ∑ x ∈ Icc (1 : ℕ) 3, ‖f x‖ := norm_sum_le _ _
      _ = _ := by simp [hf, Nat.card_Icc]
  have hs : ‖∑ x ∈ Icc (1 : ℕ) 3, f x‖ ^ 2 ≤ 9 := by
    nlinarith [norm_nonneg (∑ x ∈ Icc (1 : ℕ) 3, f x)]
  refine hs.trans (le_min ?_ ?_)
  · have hlog : 0 ≤ Real.log (9 / 7) := Real.log_nonneg (by norm_num)
    have h₁ : 0 ≤ 14 / Real.pi * Real.log (9 / 7) := by positivity
    have h₂ : 0 ≤ 168 / (40 * Real.pi) := by positivity
    linarith
  · have hlog : (0.69 : ℝ) < Real.log 3 := by
      calc
        _ < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
        _ < _ := Real.log_lt_log (by norm_num) (by norm_num)
    apply (mul_le_mul_iff_right₀ Real.pi_pos).mp
    calc
      _ ≤ 14 * Real.log 3 + (0.368 * 7 + 3) * Real.pi + 7 / 3 + 168 / 40 := by
        linarith [Real.pi_lt_four]
      _ = _ := by field_simp; ring

example :
    ‖∑ x ∈ Icc (1 : ℕ) 3, exp (2 * Real.pi * I * ((x : ℤ) ^ 2 - x + 2 : ℤ) / 7)‖ ^ 2 ≤
      min (14 / Real.pi * Real.log (9 / 7) + 1.366 * 7 + 9 + 168 / (40 * Real.pi))
        (14 / Real.pi * Real.log 3 + 0.368 * 7 + 3 + 7 / (3 * Real.pi) +
          168 / (40 * Real.pi)) := by
  have hB : Real.sqrt (7 : ℝ) < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have h := norm_sq_incomplete_quadratic_sum_le 7 (by decide) 1 (-1) 2 (by decide) 3
    (by exact hB) (by norm_num)
  norm_num [sub_eq_add_neg, mul_comm Real.pi] at h ⊢
  exact h

end MathlibExtTest.ReciprocalSineSum
