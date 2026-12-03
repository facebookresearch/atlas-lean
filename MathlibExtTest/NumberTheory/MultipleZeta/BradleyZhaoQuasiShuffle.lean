/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle

/-! # Tests for the general and Bradley–Zhao quasi-shuffle products -/

open Finset PowerSeries

namespace MetaMathlibExt

private lemma coeff_one_inv_one_sub_X_pow {m : ℕ} (hm : 0 < m) :
    coeff 1 ((1 - X ^ m : ℚ⟦X⟧)⁻¹) = if 1 = m then 1 else 0 := by
  have hInv := PowerSeries.mul_inv_cancel (1 - (X : ℚ⟦X⟧) ^ m) (by simp [hm.ne'])
  rw [sub_mul, one_mul] at hInv
  have h := congrArg (fun p : ℚ⟦X⟧ => coeff 1 p) hInv
  simpa [coeff_one_mul, constantCoeff_inv, hm.ne', coeff_one, coeff_X_pow, sub_eq_zero] using h

-- Compute each term directly from its finite sum; this does not use the product theorem.
private lemma low_coefficients :
    coeff 0 (bzQMZV [2]) = 0 ∧ coeff 1 (bzQMZV [2]) = 1 ∧ coeff 2 (bzQMZV [2]) = 3 ∧
    coeff 2 (bzQMZV [2, 2]) = 0 ∧ coeff 3 (bzQMZV [2, 2]) = 1 ∧
    coeff 2 (bzQMZV [4]) = 0 ∧ coeff 3 (bzQMZV [4]) = 1 ∧
    coeff 2 (bzQMZV [3]) = 1 ∧ coeff 3 (bzQMZV [3]) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_bzQMZV_eq_coeff_partial _ (by decide) (M := 4) (by decide)]
    norm_num [qMZVPartial, ← Ico_add_one_left_eq_Ioo,
      sum_Ico_eq_sum_range, sum_range_succ, ← pow_mul, mul_assoc, coeff_X_pow_mul',
      coeff_one_pow, coeff_one_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv,
      coeff_one_inv_one_sub_X_pow]
  all_goals
    rw [← PowerSeries.inv_pow, coeff_one_pow]
    have h : coeff 1 ((1 - X : ℚ⟦X⟧)⁻¹) = 1 := by
      simpa using coeff_one_inv_one_sub_X_pow (m := 1) (by decide)
    norm_num [h, constantCoeff_inv]

-- Both interleavings contribute; the two merged letters have different weights.
private lemma shuffle_two_two : quasiShuffle (fun a b : ℕ => [a + b, a + b - 1]) [2] [2] =
    [[2, 2], [2, 2], [4], [3]] := by
  cbv

example : coeff 2 (bzQMZV [2] * bzQMZV [2]) = 1 ∧
    coeff 3 (bzQMZV [2] * bzQMZV [2]) = 6 := by
  obtain ⟨h₀, h₁, h₂, _⟩ := low_coefficients
  constructor <;> rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [sum_range_succ, h₀, h₁, h₂]

example : coeff 2 (bzQMZV [2, 2] + bzQMZV [2, 2] + bzQMZV [4] + bzQMZV [3]) = 1 ∧
    coeff 3 (bzQMZV [2, 2] + bzQMZV [2, 2] + bzQMZV [4] + bzQMZV [3]) = 6 := by
  obtain ⟨_, _, _, h₂₂, h₂₃, h₄₂, h₄₃, h₃₂, h₃₃⟩ := low_coefficients
  constructor <;> norm_num [h₂₂, h₂₃, h₄₂, h₄₃, h₃₂, h₃₃]

example : bzQMZV [] = 1 := by
  ext N
  rw [coeff_bzQMZV_eq_coeff_partial [] (by simp) (Nat.lt_succ_self N)]
  rw [List.map_nil]
  rfl

example : quasiShuffle (fun a b : ℕ => [a + b, a + b - 1]) [] [2] = [[2]] ∧
    quasiShuffle (fun a b : ℕ => [a + b, a + b - 1]) [2] [] = [[2]] := by
  constructor <;> cbv

-- The public theorem rewrites multiplication to the explicit list of summands.
example : bzQMZV [2] * bzQMZV [2] = bzQMZV [2, 2] + bzQMZV [2, 2] + bzQMZV [4] + bzQMZV [3] := by
  rw [bzQMZV_mul_eq_sum_quasiShuffle [2] [2] (by decide) (by decide) (by decide) (by decide),
    shuffle_two_two]
  simp [add_assoc]

section GeneralQuasiShuffle

local notation "a" => ((1, Polynomial.X) : ℕ × Polynomial ℚ)
local notation "c" => ((2, Polynomial.X ^ 2) : ℕ × Polynomial ℚ)
local notation "merge" =>
  (fun (b d : ℕ × Polynomial ℚ) => [(Prod.fst b + Prod.fst d, Prod.snd b * Prod.snd d)])

private lemma singleton_shuffle : quasiShuffle merge [a] [a] = [[a, a], [a, a], [c]] := by
  rw [pow_two]
  cbv

private lemma coeff_one_inv_one_sub_X : coeff 1 ((1 - X : ℚ⟦X⟧)⁻¹) = 1 := by
  simpa using coeff_one_inv_one_sub_X_pow (m := 1) (by decide)

-- Compute the word evaluations separately, without using the multiplication formula.
private lemma general_low_coefficients :
    coeff 0 (qMZV [a]) = 0 ∧ coeff 1 (qMZV [a]) = 1 ∧ coeff 2 (qMZV [a]) = 2 ∧
    coeff 2 (qMZV [a, a]) = 0 ∧ coeff 3 (qMZV [a, a]) = 1 ∧
    coeff 2 (qMZV [c]) = 1 ∧ coeff 3 (qMZV [c]) = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_qMZV_eq_coeff_partial _ (by simp [Polynomial.coeff_X_pow]) (M := 5) (by decide)]
    norm_num [qMZVPartial, ← Ico_add_one_left_eq_Ioo,
      sum_Ico_eq_sum_range, sum_range_succ, ← pow_mul, mul_assoc, coeff_X_pow_mul',
      coeff_one_pow, coeff_one_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv,
      coeff_one_inv_one_sub_X_pow, coeff_one_inv_one_sub_X]
  rw [← PowerSeries.inv_pow, coeff_one_pow]
  norm_num [coeff_one_inv_one_sub_X, constantCoeff_inv]

example : coeff 2 (qMZV [a] * qMZV [a]) = 1 ∧ coeff 3 (qMZV [a] * qMZV [a]) = 4 := by
  obtain ⟨h₀, h₁, h₂, _⟩ := general_low_coefficients
  constructor <;> rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk] <;>
    norm_num [sum_range_succ, h₀, h₁, h₂]

-- Both orderings occur, even when the input letters are equal.
example : coeff 2 ((quasiShuffle merge [a] [a]).map qMZV).sum = 1 ∧
    coeff 3 ((quasiShuffle merge [a] [a]).map qMZV).sum = 4 := by
  obtain ⟨_, _, _, h₂, h₃, h₄, h₅⟩ := general_low_coefficients
  constructor <;> norm_num [singleton_shuffle, h₂, h₃, h₄, h₅]

-- The two computations at cutoffs 3 and 5 retain the same degree-two terms.
example : coeff 2 (qMZVPartial [a] 3) = 2 ∧ coeff 2 (qMZVPartial [a] 5) = 2 := by
  constructor <;>
    norm_num [qMZVPartial, ← Ico_add_one_left_eq_Ioo,
      sum_Ico_eq_sum_range, sum_range_succ, coeff_X_pow_mul', coeff_zero_eq_constantCoeff,
      constantCoeff_inv, coeff_one_inv_one_sub_X_pow, coeff_one_inv_one_sub_X]

example : qMZV [a] * qMZV [a] = qMZV [a, a] + qMZV [a, a] + qMZV [c] := by
  rw [qMZV_mul_eq_sum_quasiShuffle [a] [a] (by simp) (by simp) (by simp) (by simp),
    singleton_shuffle]
  simp [add_assoc]

-- A zero-weight letter may have a nonzero constant numerator in the interior of a word.
local notation "e" => ((0, 1) : ℕ × Polynomial ℚ)

private lemma zero_tail_shuffle : quasiShuffle merge [a, e] [a] =
    [[a, e, a], [a, a, e], [a, a], [a, a, e], [c, e]] := by
  have h : quasiShuffle merge [a, e] [a] =
      [[a, e, a], [a, a, e], [a, (1, 1 * Polynomial.X)], [a, a, e],
        [(2, Polynomial.X * Polynomial.X), e]] := by cbv
  simpa only [one_mul, pow_two] using h

-- At degree two the only contributing index pair for [a, e] is (2, 1). At degree three,
-- [a, e, a], [a, a, e], and [c, e] all have too large a minimum degree.
private lemma zero_tail_coefficients :
    coeff 0 (qMZV [a, e]) = 0 ∧ coeff 1 (qMZV [a, e]) = 0 ∧ coeff 2 (qMZV [a, e]) = 1 ∧
    coeff 3 (qMZV [a, e, a]) = 0 ∧ coeff 3 (qMZV [a, a, e]) = 0 ∧ coeff 3 (qMZV [c, e]) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [coeff_qMZV_eq_coeff_partial _ (by simp [Polynomial.coeff_X_pow]) (M := 4) (by decide)]
    norm_num [qMZVPartial, ← Ico_add_one_left_eq_Ioo,
      sum_Ico_eq_sum_range, sum_range_succ, ← pow_mul, mul_assoc, coeff_X_pow_mul',
      coeff_one_pow, coeff_one_mul, coeff_zero_eq_constantCoeff, constantCoeff_inv,
      coeff_one_inv_one_sub_X_pow, coeff_one_inv_one_sub_X]

example : coeff 3 (qMZV [a, e] * qMZV [a]) = 1 := by
  obtain ⟨hu₀, hu₁, hu₂, _⟩ := zero_tail_coefficients
  obtain ⟨ha₀, ha₁, _⟩ := general_low_coefficients
  rw [coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  norm_num [sum_range_succ, hu₀, hu₁, hu₂, ha₀, ha₁]

-- Only the word [a, a] formed by merging the interior letter with a contributes.
example : coeff 3 ((quasiShuffle merge [a, e] [a]).map qMZV).sum = 1 := by
  obtain ⟨_, _, _, h₁, h₂, h₃⟩ := zero_tail_coefficients
  obtain ⟨_, _, _, _, haa, _⟩ := general_low_coefficients
  norm_num [zero_tail_shuffle, h₁, h₂, h₃, haa]

example : qMZV [a, e] * qMZV [a] = ((quasiShuffle merge [a, e] [a]).map qMZV).sum :=
  qMZV_mul_eq_sum_quasiShuffle [a, e] [a] (by simp) (by simp) (by simp) (by simp)

end GeneralQuasiShuffle

end MetaMathlibExt
