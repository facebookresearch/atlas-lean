/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.ParallelogramSquareUniquenessMain

/-!
# Tests for parallelogram uniqueness of squares
-/

open ArithmeticFunction MetaMathlibExt

private abbrev squares : ArithmeticFunction ℂ :=
  (ArithmeticFunction.pow 2 : ArithmeticFunction ℕ)

-- Check directly that the square function meets the hypotheses, without using uniqueness.
private theorem squares_hypotheses : squares.IsMultiplicative ∧ squares 4 ≠ 0 ∧
    ∀ m n : ℕ, 0 < n → n < m →
      squares (m ^ 2 + n ^ 2) + squares (m ^ 2 - n ^ 2) =
        2 * squares (m ^ 2) + 2 * squares (n ^ 2) := by
  refine ⟨ArithmeticFunction.isMultiplicative_pow.natCast, ?_, ?_⟩
  · norm_num [squares, ArithmeticFunction.pow_apply]
  · intro m n _ hnm
    have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hnm.le 2
    simp only [squares, ArithmeticFunction.natCoe_apply, ArithmeticFunction.pow_apply,
      show (2 : ℕ) ≠ 0 by decide, false_and, ite_false, Nat.cast_add,
      Nat.cast_sub hle, Nat.cast_pow]
    ring

-- Check both exponent parities directly at the first odd prime, without the induction theorem.
example : squares (3 ^ 2) = 81 ∧ squares (3 ^ 3) = 729 := by
  norm_num [squares, ArithmeticFunction.pow_apply]

section

variable (f : ArithmeticFunction ℂ) (hf : f.IsMultiplicative)
variable (hpar : ∀ m n : ℕ, 0 < n → n < m →
  f (m ^ 2 + n ^ 2) + f (m ^ 2 - n ^ 2) = 2 * f (m ^ 2) + 2 * f (n ^ 2))
variable (h4 : f 4 ≠ 0)

-- The conclusion includes zero as well as the initial values that distinguish the square solution.
example : f 0 = 0 ∧ f 4 = 16 ∧ f 11 = 121 := by
  have h := multiplicative_parallelogram_squares_eq_sq f hf hpar h4
  have h₀ : f 0 = 0 := by
    simpa only [Nat.cast_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h 0
  have h₄ := h 4
  have h₁₁ := h 11
  norm_num at h₄ h₁₁
  exact ⟨h₀, h₄, h₁₁⟩

-- Both exponent parities and coprime products are covered beyond the initial values.
example : f (2 ^ 7) = 16384 ∧ f (19 ^ 2) = 130321 ∧ f (4 * 23 ^ 3) = (48668 : ℂ) ^ 2 := by
  have h := multiplicative_parallelogram_squares_eq_sq f hf hpar h4
  have heven := h (19 ^ 2)
  have hodd := h (2 ^ 7)
  norm_num at heven hodd
  exact ⟨hodd, heven, h (4 * 23 ^ 3)⟩

end

namespace MetaMathlibExt

private def residueValue (n : ℕ) : ℂ :=
  if n % 4 = 0 then 0 else if n % 4 = 2 then 4 else 1

private def residueModel : ArithmeticFunction ℂ :=
  ⟨residueValue, by simp [residueValue]⟩

private theorem residueModel_multiplicative : residueModel.IsMultiplicative := by
  refine ⟨by norm_num [residueModel, residueValue], ?_⟩
  intro a b hab
  have hcop : ¬ (2 ∣ a ∧ 2 ∣ b) := by
    rintro ⟨ha, hb⟩
    have h := Nat.dvd_gcd ha hb
    rw [hab.gcd_eq_one] at h
    omega
  have ha : a % 4 < 4 := Nat.mod_lt _ (by decide)
  have hb : b % 4 < 4 := Nat.mod_lt _ (by decide)
  change residueValue (a * b) = residueValue a * residueValue b
  unfold residueValue
  rw [Nat.mul_mod]
  interval_cases h₁ : a % 4 <;> interval_cases h₂ : b % 4 <;> norm_num
  exact hcop ⟨by omega, by omega⟩

private theorem square_mod_four (a : ℕ) : a ^ 2 % 4 = if a % 2 = 0 then 0 else 1 := by
  have ha : a % 4 < 4 := Nat.mod_lt _ (by decide)
  rw [pow_two, Nat.mul_mod]
  interval_cases hr : a % 4
  · have h : a % 2 = 0 := by omega
    norm_num [h]
  · have h : a % 2 ≠ 0 := by omega
    norm_num [h]
  · have h : a % 2 = 0 := by omega
    norm_num [h]
  · have h : a % 2 ≠ 0 := by omega
    norm_num [h]

private theorem residueModel_parallelogram (m n : ℕ) (_ : 0 < n) (hmn : n < m) :
    residueModel (m ^ 2 + n ^ 2) + residueModel (m ^ 2 - n ^ 2) =
      2 * residueModel (m ^ 2) + 2 * residueModel (n ^ 2) := by
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
  have hm := square_mod_four m
  have hn := square_mod_four n
  have ha : (m ^ 2 + n ^ 2) % 4 = (m ^ 2 % 4 + n ^ 2 % 4) % 4 := Nat.add_mod _ _ _
  have hs : (m ^ 2 - n ^ 2) % 4 = (m ^ 2 % 4 + 4 - n ^ 2 % 4) % 4 := by omega
  change residueValue (m ^ 2 + n ^ 2) + residueValue (m ^ 2 - n ^ 2) =
    2 * residueValue (m ^ 2) + 2 * residueValue (n ^ 2)
  by_cases h₁ : m % 2 = 0 <;> by_cases h₂ : n % 2 = 0 <;>
    simp only [h₁, h₂, ite_true, ite_false] at hm hn <;>
    norm_num [residueValue, ha, hs, hm, hn]

-- The first zero value is at exponent two, not one. Both parities occur above it.
example : residueModel (2 ^ 1) = 4 ∧ residueModel (2 ^ 4) = 0 ∧
    residueModel (2 ^ 5) = 0 := by
  norm_num [residueModel, residueValue]

example : squares (2 ^ 4) = 256 ∧ squares (2 ^ 5) = 1024 := by
  norm_num [squares, ArithmeticFunction.pow_apply]

example : residueModel (2 ^ 5) = 0 :=
  (parallelogram_multiplicative_two_pow residueModel residueModel_multiplicative
    residueModel_parallelogram).1 (by norm_num [residueModel, residueValue]) 5 (by decide)

example : squares (2 ^ 5) = 1024 := by
  obtain ⟨hmul, h4, hpar⟩ := squares_hypotheses
  have h := (parallelogram_multiplicative_two_pow squares hmul hpar).2 h4 5 (by decide)
  simpa only [show (2 : ℂ) ^ (2 * 5) = 1024 by norm_num] using h

end MetaMathlibExt
