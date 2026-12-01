/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.LucasTriangularSquareDifference

/-! # Tests for weighted identities of squared Lucas triangular numbers -/

open MetaMathlibExt

private noncomputable def fibonacciParameters : LucasParameters where
  s := 1
  t := 1
  s_ne_zero := one_ne_zero
  t_ne_zero := one_ne_zero
  bracket_ne_zero n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨h₀, h₁, hrec⟩ := lucasBracketAux_recurrence 1 1
    have hpos (j : ℕ) : 0 < lucasBracketAux 1 1 (j + 1) ∧ 0 ≤ lucasBracketAux 1 1 j := by
      induction j with
      | zero => norm_num [h₀, h₁]
      | succ j ih =>
        refine ⟨?_, ih.1.le⟩
        rw [show j.succ + 1 = j + 2 by omega, hrec j, one_mul, one_mul]
        exact add_pos_of_pos_of_nonneg ih.1 ih.2
    exact (hpos m).1.ne'

-- At n = 1 both triangular terms are nonzero. The left side is 4 - 1 and the right is 3.
example :
    lucasnomial fibonacciParameters (1 + 2) 2 ^ 2 -
        fibonacciParameters.t ^ 2 * lucasnomial fibonacciParameters (1 + 1) 2 ^ 2 =
      (lucasBracket fibonacciParameters (1 + 2) + fibonacciParameters.t *
        lucasBracket fibonacciParameters 1) / fibonacciParameters.s *
          lucasBracket fibonacciParameters (1 + 1) ^ 3 := by
  have hs : fibonacciParameters.s = 1 := rfl
  have ht : fibonacciParameters.t = 1 := rfl
  obtain ⟨h₀, h₁⟩ := lucasBracket_zero_one fibonacciParameters
  have h₂ : lucasBracket fibonacciParameters (1 + 1) = 1 := by
    simpa only [zero_add, hs, ht, h₀, h₁, one_mul, add_zero] using
      lucasBracket_add_two fibonacciParameters 0
  have h₃ : lucasBracket fibonacciParameters (1 + 2) = 2 := by
    rw [lucasBracket_add_two fibonacciParameters 1, h₂, h₁, hs, ht]
    norm_num
  rw [lucasnomial_succ_two fibonacciParameters 2, lucasnomial_succ_two fibonacciParameters 1,
    h₃, h₂, h₁, hs, ht]
  norm_num

example :
    lucasnomial fibonacciParameters (0 + 2) 2 ^ 2 -
        fibonacciParameters.t ^ 2 * lucasnomial fibonacciParameters (0 + 1) 2 ^ 2 =
      (lucasBracket fibonacciParameters (0 + 2) + fibonacciParameters.t *
        lucasBracket fibonacciParameters 0) / fibonacciParameters.s *
          lucasBracket fibonacciParameters (0 + 1) ^ 3 :=
  lucasTriangular_sq_sub_sq fibonacciParameters 0

private noncomputable def twoParameters : LucasParameters where
  s := 2
  t := 2
  s_ne_zero := by norm_num
  t_ne_zero := by norm_num
  bracket_ne_zero n hn := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    obtain ⟨h₀, h₁, hrec⟩ := lucasBracketAux_recurrence 2 2
    have hpos (j : ℕ) : 0 < lucasBracketAux 2 2 (j + 1) ∧ 0 ≤ lucasBracketAux 2 2 j := by
      induction j with
      | zero => norm_num [h₀, h₁]
      | succ j ih =>
        refine ⟨?_, ih.1.le⟩
        rw [show j.succ + 1 = j + 2 by omega, hrec j]
        exact add_pos_of_pos_of_nonneg (mul_pos (by norm_num) ih.1)
          (mul_nonneg (by norm_num) ih.2)
    exact (hpos m).1.ne'

private lemma twoParameters_brackets :
    lucasBracket twoParameters 0 = 0 ∧ lucasBracket twoParameters 1 = 1 ∧
      lucasBracket twoParameters 2 = 2 ∧ lucasBracket twoParameters 3 = 6 := by
  have hs : twoParameters.s = 2 := rfl
  have ht : twoParameters.t = 2 := rfl
  obtain ⟨h₀, h₁⟩ := lucasBracket_zero_one twoParameters
  have h₂ : lucasBracket twoParameters 2 = 2 := by
    have h := lucasBracket_add_two twoParameters 0
    norm_num [hs, ht, h₀, h₁] at h
    exact h
  have h₃ : lucasBracket twoParameters 3 = 6 := by
    have h := lucasBracket_add_two twoParameters 1
    norm_num [hs, ht, h₁, h₂] at h
    exact h
  exact ⟨h₀, h₁, h₂, h₃⟩

-- Nonunit parameters detect both a missing square on t and a missing division by s.
example :
    lucasnomial twoParameters 3 2 ^ 2 -
        twoParameters.t ^ 2 * lucasnomial twoParameters 2 2 ^ 2 = 32 ∧
      (lucasBracket twoParameters 3 + twoParameters.t * lucasBracket twoParameters 1) /
        twoParameters.s * lucasBracket twoParameters 2 ^ 3 = 32 := by
  have hs : twoParameters.s = 2 := rfl
  have ht : twoParameters.t = 2 := rfl
  obtain ⟨_, h₁, h₂, h₃⟩ := twoParameters_brackets
  constructor
  · have h₃₂ := lucasnomial_succ_two twoParameters 2
    have h₂₂ := lucasnomial_succ_two twoParameters 1
    norm_num [h₁, h₂, h₃] at h₃₂ h₂₂
    norm_num [h₃₂, h₂₂, ht]
  · norm_num [hs, ht, h₁, h₂, h₃]

-- At n = 2 the nonunit weight is 4, so the left side is 4 + 32 and the right side is 6².
example :
    (∑ k ∈ Finset.Icc 1 2, twoParameters.t ^ (2 * (2 - k)) *
      ((lucasBracket twoParameters (k + 1) + twoParameters.t *
        lucasBracket twoParameters (k - 1)) / twoParameters.s) * lucasBracket twoParameters k ^ 3) =
      36 ∧ lucasnomial twoParameters 3 2 ^ 2 = 36 := by
  have hs : twoParameters.s = 2 := rfl
  have ht : twoParameters.t = 2 := rfl
  obtain ⟨h₀, h₁, h₂, h₃⟩ := twoParameters_brackets
  constructor
  · norm_num [Finset.sum_Icc_succ_top, hs, ht, h₀, h₁, h₂, h₃]
  · norm_num [lucasnomial_succ_two twoParameters 2, h₂, h₃]

example :
    (∑ k ∈ Finset.Icc 1 2, twoParameters.t ^ (2 * (2 - k)) *
      ((lucasBracket twoParameters (k + 1) + twoParameters.t *
        lucasBracket twoParameters (k - 1)) / twoParameters.s) * lucasBracket twoParameters k ^ 3) =
      lucasnomial twoParameters 3 2 ^ 2 :=
  sum_cubes_eq_lucasTriangular_sq twoParameters 2
