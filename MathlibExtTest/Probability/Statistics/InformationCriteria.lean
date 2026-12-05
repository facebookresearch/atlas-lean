/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.InformationCriteria
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum

/-!
# Tests for the Bayesian information criterion and the integrated completed likelihood

* `bic 1 2 3 = 1 - log 3`, which is not `1`, and `bic (-5) 4 1 = -5` because `log 1 = 0`.
* The membership probabilities `(1/3, 2/3)` of one observation have classification entropy
  `log 3 - (2/3) log 2 > 0`, so `icl 1 2 1` is `1 - log 3 + (2/3) log 2`, strictly below `bic`;
  the hard memberships `(1, 0)` and `(0, 1)` of two observations have entropy `0`, and then `icl`
  equals `bic`.
* The membership probabilities `(1/2, 1/4, 1/4)` of one observation in three components, a row
  that `t ↦ 1 - t` does not preserve, have classification entropy `(3/2) log 2`.
-/

@[expose] public section

open Real ProbabilityTheory

namespace MathlibExtTest.Probability.Statistics.InformationCriteria

example : bic 1 2 3 = 1 - log 3 := by
  norm_num [bic]

example : bic 1 2 3 ≠ 1 := by
  have : 0 < log 3 := log_pos (by norm_num)
  rw [bic]
  intro h
  push_cast at h
  linarith

example : bic (-5) 4 1 = -5 := by
  norm_num [bic]

/-- One observation with membership probabilities `(1/3, 2/3)`. -/
noncomputable def tSoft : Fin 1 → Fin 2 → ℝ := fun _ => ![1 / 3, 2 / 3]

/-- Two observations with the hard memberships `(1, 0)` and `(0, 1)`. -/
noncomputable def tHard : Fin 2 → Fin 2 → ℝ := ![![1, 0], ![0, 1]]

theorem classificationEntropy_tSoft : classificationEntropy tSoft = log 3 - 2 / 3 * log 2 := by
  have h1 : log (1 / 3 : ℝ) = -log 3 := by rw [one_div, log_inv]
  have h2 : log (2 / 3 : ℝ) = log 2 - log 3 := log_div (by norm_num) (by norm_num)
  simp only [classificationEntropy, tSoft, Fin.sum_univ_one, Fin.sum_univ_two, negMulLog,
    Matrix.cons_val_zero, Matrix.cons_val_one, h1, h2]
  ring

theorem classificationEntropy_tSoft_pos : 0 < classificationEntropy tSoft := by
  rw [classificationEntropy_tSoft]
  have h2 : 0 < log 2 := log_pos (by norm_num)
  have h23 : log 2 < log 3 := log_lt_log (by norm_num) (by norm_num)
  linarith

example : icl 1 2 1 tSoft = 1 - log 3 + 2 / 3 * log 2 := by
  rw [icl, classificationEntropy_tSoft]
  norm_num [bic]
  ring

example : icl 1 2 1 tSoft < bic 1 2 1 := by
  have := classificationEntropy_tSoft_pos
  rw [icl]
  linarith

-- The same value through the `t log t` form.
example : icl 1 2 1 tSoft =
    bic 1 2 1 + (1 / 3 * log (1 / 3) + 2 / 3 * log (2 / 3)) := by
  rw [icl_eq_bic_add_sum_mul_log]
  simp [tSoft, Fin.sum_univ_two]

theorem classificationEntropy_tHard : classificationEntropy tHard = 0 := by
  simp [classificationEntropy, tHard, Fin.sum_univ_two]

example : classificationEntropy tSoft ≠ 0 := classificationEntropy_tSoft_pos.ne'

example : icl 7 3 2 tHard = bic 7 3 2 := by
  rw [icl, classificationEntropy_tHard, sub_zero]

example : icl 7 3 2 tHard = 7 - 3 / 2 * log 2 := by
  rw [icl, classificationEntropy_tHard, sub_zero]
  norm_num [bic]

/-- One observation with membership probabilities `(1/2, 1/4, 1/4)`. -/
noncomputable def tThree : Fin 1 → Fin 3 → ℝ := fun _ => ![1 / 2, 1 / 4, 1 / 4]

example : classificationEntropy tThree = 3 / 2 * log 2 := by
  have h4 : log (4 : ℝ) = 2 * log 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num
  simp [classificationEntropy, tThree, Fin.sum_univ_three, negMulLog, h4]
  ring

end MathlibExtTest.Probability.Statistics.InformationCriteria
