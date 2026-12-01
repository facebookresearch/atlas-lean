/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import MathlibExt.NumberTheory.ArithmeticFunction.ParallelogramSquareUniquenessMain

/-!
# Independent models for the powers-of-two parallelogram theorem

Evaluate the odd/even residue model and the square model directly, then use each one as a client
of the appropriate branch of the theorem.
-/

namespace MetaMathlibExt

open ArithmeticFunction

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

private def squareModel : ArithmeticFunction ℂ :=
  ⟨fun n => (n : ℂ) ^ 2, by simp⟩

private theorem squareModel_multiplicative : squareModel.IsMultiplicative := by
  refine ⟨by norm_num [squareModel], ?_⟩
  intro a b _
  simp only [squareModel, ArithmeticFunction.coe_mk, Nat.cast_mul, mul_pow]

private theorem squareModel_parallelogram (m n : ℕ) (_ : 0 < n) (hmn : n < m) :
    squareModel (m ^ 2 + n ^ 2) + squareModel (m ^ 2 - n ^ 2) =
      2 * squareModel (m ^ 2) + 2 * squareModel (n ^ 2) := by
  have hle : n ^ 2 ≤ m ^ 2 := Nat.pow_le_pow_left hmn.le 2
  simp only [squareModel, ArithmeticFunction.coe_mk, Nat.cast_add, Nat.cast_pow, Nat.cast_sub hle]
  ring

-- The first zero value is at exponent two, not one. Both parities occur above it.
example : residueModel (2 ^ 1) = 4 ∧ residueModel (2 ^ 4) = 0 ∧
    residueModel (2 ^ 5) = 0 := by
  norm_num [residueModel, residueValue]

example : squareModel (2 ^ 4) = 256 ∧ squareModel (2 ^ 5) = 1024 := by
  norm_num [squareModel]

example : residueModel (2 ^ 5) = 0 :=
  (parallelogram_multiplicative_two_pow residueModel residueModel_multiplicative
    residueModel_parallelogram).1 (by norm_num [residueModel, residueValue]) 5 (by decide)

example : squareModel (2 ^ 5) = 1024 := by
  have h := (parallelogram_multiplicative_two_pow squareModel squareModel_multiplicative
    squareModel_parallelogram).2 (by norm_num [squareModel]) 5 (by decide)
  simpa only [show (2 : ℂ) ^ (2 * 5) = 1024 by norm_num] using h

end MetaMathlibExt
