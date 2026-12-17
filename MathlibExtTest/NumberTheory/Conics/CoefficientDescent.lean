/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Conics.CoefficientDescent
import Mathlib.Tactic.NormNum

example : ∃ r c : ℤ, 2 * |r| ≤ 11 ∧ r ^ 2 - 3 = 11 * c ∧ 0 < |c| ∧ |c| < 11 ∧
    ((∃ x y : ℚ, x ^ 2 - 3 * y ^ 2 = 11) ↔ ∃ x y : ℚ, x ^ 2 - 3 * y ^ 2 = c) := by
  apply Int.exists_smaller_norm_coefficient (t := 5) (by decide) (by decide) _ (by decide)
  rintro ⟨n,hn⟩
  have hm := congrArg (fun k : ℤ ↦ k % 4) hn
  rw [Int.mul_emod] at hm; have h₀ := Int.emod_nonneg n (by decide : (4 : ℤ) ≠ 0)
  have h₁ := Int.emod_lt_of_pos n (by decide : (0 : ℤ) < 4)
  generalize n % 4 = m at hm h₀ h₁
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with h | h | h | h <;>
    rw [h] at hm <;> norm_num at hm
