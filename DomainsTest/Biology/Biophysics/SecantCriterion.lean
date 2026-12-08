/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.SecantCriterion
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Tests for the secant criterion

Uniform three-dimensional cycles and nonuniform four-dimensional cycles are tested
below, at, and above the strict secant threshold.

Sources: M. Arcak, E. D. Sontag, "Diagonal stability of a class of cyclic systems and its
connection with the secant criterion", Automatica 42 (2006) 1531–1537, matrix (2), condition (3),
Theorem 1.
-/

@[expose] public section

namespace DomainsTest.Biology.Biophysics.SecantCriterion

open WantedExt.Biology.Biophysics.SecantCriterionWanted

example : IsDiagonallyStable (cyclicMatrix (fun _ : Fin 3 => 1) (fun _ => 1)) := by
  apply (isDiagonallyStable_cyclicMatrix_iff (n := 2) (by norm_num)
    (by intro i; norm_num) (by intro i; norm_num)).mpr
  norm_num [Fin.prod_univ_succ, Real.cos_pi_div_three]

example : ¬IsDiagonallyStable (cyclicMatrix (fun _ : Fin 3 => 1) (fun _ => 2)) := by
  rw [isDiagonallyStable_cyclicMatrix_iff (n := 2) (by norm_num)
    (by intro i; norm_num) (by intro i; norm_num)]
  norm_num [Fin.prod_univ_succ, Real.cos_pi_div_three]

example : ¬IsDiagonallyStable (cyclicMatrix (fun _ : Fin 3 => 1) (fun _ => 3)) := by
  rw [isDiagonallyStable_cyclicMatrix_iff (n := 2) (by norm_num)
    (by intro i; norm_num) (by intro i; norm_num)]
  norm_num [Fin.prod_univ_succ, Real.cos_pi_div_three]

private theorem secant_four : (1 / Real.cos (Real.pi / 4)) ^ (4 : ℕ) = (4 : ℝ) := by
  have hs : Real.sqrt 2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [Real.cos_pi_div_four]
  field_simp [hn]
  nlinarith [sq_nonneg (Real.sqrt 2 ^ 2 - 2)]

example : IsDiagonallyStable (cyclicMatrix ![1, 2, 3, 4] ![1, 1, 1, 1]) := by
  apply (isDiagonallyStable_cyclicMatrix_iff (n := 3) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)).mpr
  have hden : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [hden, secant_four]
  norm_num [Fin.prod_univ_succ]

example : ¬IsDiagonallyStable (cyclicMatrix ![1, 2, 3, 4] ![96, 1, 1, 1]) := by
  rw [isDiagonallyStable_cyclicMatrix_iff (n := 3) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)]
  have hden : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [hden, secant_four]
  norm_num [Fin.prod_univ_succ]

example : ¬IsDiagonallyStable (cyclicMatrix ![1, 2, 3, 4] ![120, 1, 1, 1]) := by
  rw [isDiagonallyStable_cyclicMatrix_iff (n := 3) (by norm_num)
    (by intro i; fin_cases i <;> norm_num) (by intro i; fin_cases i <;> norm_num)]
  have hden : ((3 : ℕ) : ℝ) + 1 = 4 := by norm_num
  rw [hden, secant_four]
  norm_num [Fin.prod_univ_succ]

end DomainsTest.Biology.Biophysics.SecantCriterion
