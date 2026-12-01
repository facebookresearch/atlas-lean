/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.LucasTetrahedralRecurrence

/-! # Tests for the difference of squared Lucas triangular numbers -/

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
  obtain ⟨h₀, h₁⟩ := lucasBracket_initial fibonacciParameters
  have h₂ : lucasBracket fibonacciParameters (1 + 1) = 1 := by
    simpa only [zero_add, hs, ht, h₀, h₁, one_mul, add_zero] using
      bracket_succ_succ fibonacciParameters 0
  have h₃ : lucasBracket fibonacciParameters (1 + 2) = 2 := by
    rw [bracket_succ_succ fibonacciParameters 1, h₂, h₁, hs, ht]
    norm_num
  rw [lucasnomial_add_two_two fibonacciParameters 1,
    show lucasnomial fibonacciParameters (1 + 1) 2 =
      lucasBracket fibonacciParameters (1 + 1) * lucasBracket fibonacciParameters 1 /
        fibonacciParameters.s from lucasnomial_add_two_two fibonacciParameters 0,
    h₃, h₂, h₁, hs, ht]
  norm_num

example :
    lucasnomial fibonacciParameters (0 + 2) 2 ^ 2 -
        fibonacciParameters.t ^ 2 * lucasnomial fibonacciParameters (0 + 1) 2 ^ 2 =
      (lucasBracket fibonacciParameters (0 + 2) + fibonacciParameters.t *
        lucasBracket fibonacciParameters 0) / fibonacciParameters.s *
          lucasBracket fibonacciParameters (0 + 1) ^ 3 :=
  lucasTriangular_sq_sub_sq fibonacciParameters 0
