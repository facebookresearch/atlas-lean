/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Recurrences.KJacobsthalBinet
import MathlibExt.NumberTheory.Recurrences.LucasBinomialSum
import MathlibExt.NumberTheory.Recurrences.LucasSequenceAddition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open MetaMathlibExt

local notation "U₁" => lucasU (kJacobsthalParams 1) 1
local notation "V₁" => lucasV (kJacobsthalParams 1) 1
local notation "U₂" => lucasU (kJacobsthalParams 1) 2
local notation "V₂" => lucasV (kJacobsthalParams 1) 2
local notation "Δ" => Real.sqrt ((1 : ℝ) ^ 2 + 8)

-- At n = 1 the difference is -2 and the norm is -8; both signs matter.
example :
    (V₁ : ℝ) - Δ * (U₁ : ℝ) = 2 * (-2) ^ (1 : ℕ) / ((1 + Δ) / 2) ^ (1 : ℕ) ∧
      V₁ ^ 2 - ((1 : ℤ) ^ 2 + 8) * U₁ ^ 2 = (-2) ^ (1 + 2 : ℕ) := by
  have hU : U₁ = 1 := by
    simpa using lucasU_eq_sum_choose (kJacobsthalParams 1) (r := 1) (by decide)
  have hU₂ : U₂ = 1 := by simpa only [Nat.cast_one] using lucasU_kJacobsthalParams_two 1
  have hV : V₁ = 1 := by
    simpa [hU, hU₂] using (lucasU_two_mul_eq_lucasU_mul_lucasV (kJacobsthalParams 1) 1).symm
  have hΔ : Δ = 3 := calc
    Δ = Real.sqrt ((3 : ℝ) ^ 2) := by norm_num
    _ = 3 := Real.sqrt_sq (by norm_num)
  rw [hU, hV, hΔ]
  norm_num

-- For k = 1 and n = 2, the recurrence gives U₂ = 1 and V₂ = 5; the roots are 2 and -1.
example :
    (V₂ : ℝ) + Δ * (U₂ : ℝ) = 2 * ((1 + Δ) / 2) ^ 2 ∧
      (V₂ : ℝ) - Δ * (U₂ : ℝ) = 2 * (-2) ^ 2 / ((1 + Δ) / 2) ^ 2 ∧
      V₂ ^ 2 - ((1 : ℤ) ^ 2 + 8) * U₂ ^ 2 = (-2) ^ (2 + 2 : ℕ) := by
  have hU : U₂ = 1 := by simpa only [Nat.cast_one] using lucasU_kJacobsthalParams_two 1
  have hV : V₂ = 5 := by simpa using lucasV_kJacobsthalParams_two 1
  have hΔ : Δ = 3 := calc
    Δ = Real.sqrt ((3 : ℝ) ^ 2) := by norm_num
    _ = 3 := Real.sqrt_sq (by norm_num)
  rw [hU, hV, hΔ]
  norm_num

-- A client can invoke the theorem even when k = 0, which the paper excludes.
example :
    lucasV (kJacobsthalParams 0) 2 ^ 2 - 8 * lucasU (kJacobsthalParams 0) 2 ^ 2 = 16 := by
  have h := (kJacobsthal_binet_identities 0 2).2.2
  norm_num at h
  exact h

-- Compute the first companion term from the positive-root identity at index one.
private theorem first_companion_term (k : ℕ) : lucasV (kJacobsthalParams k) 1 = k := by
  have h := (kJacobsthal_binet_identities k 1).1
  simp only [lucasU_one, Int.cast_one, mul_one, pow_one] at h
  have hV : (lucasV (kJacobsthalParams k) 1 : ℝ) = (k : ℝ) := by linarith only [h]
  exact_mod_cast hV

-- The zero parameter gives first terms (1, 0) and second terms (0, 4).
example :
    let L := kJacobsthalParams 0
    2 * lucasU L 2 = lucasU L 1 * lucasV L 1 + lucasU L 1 * lucasV L 1 ∧
      2 * lucasV L 2 = lucasV L 1 * lucasV L 1 + 8 * lucasU L 1 * lucasU L 1 := by
  dsimp only
  norm_num [lucasU_one, first_companion_term, lucasU_kJacobsthalParams_two,
    lucasV_kJacobsthalParams_two]

-- The ordinary Jacobsthal case gives first terms (1, 1) and second terms (1, 5).
example :
    2 * U₂ = U₁ * V₁ + U₁ * V₁ ∧ 2 * V₂ = V₁ * V₁ + 9 * U₁ * U₁ := by
  norm_num [lucasU_one, first_companion_term, lucasU_kJacobsthalParams_two,
    lucasV_kJacobsthalParams_two]

example : 2 * V₂ = V₁ * V₁ + 9 * U₁ * U₁ := by
  simpa using (kJacobsthal_add_formulas 1 1 1).2
