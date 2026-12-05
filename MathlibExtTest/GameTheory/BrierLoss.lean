/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.GameTheory.BrierLoss
import Mathlib.Algebra.BigOperators.Fin

/-!
# Checking the normalization of Brier loss

These exercises use both the categorical sum and the integral over a Bernoulli law.
-/

open MathlibExt.GameTheory.ProperScoring ProbabilityTheory
open scoped BigOperators

private noncomputable def belief : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩

example : (∫ y, (y - 3 / 4) ^ 2 ∂(bernoulliMeasure (1 : ℝ) 0 belief)) = 3 / 16 := by
  rw [integral_bernoulli_squared_error]; norm_num [belief]

example : (∫ y, (y - 1 / 2) ^ 2 ∂(bernoulliMeasure (1 : ℝ) 0 belief)) -
    (∫ y, (y - 3 / 4) ^ 2 ∂(bernoulliMeasure (1 : ℝ) 0 belief)) = 1 / 16 := by
  rw [integral_bernoulli_squared_error, integral_bernoulli_squared_error]; norm_num [belief]

example : (∫ y, (y - 1) ^ 2 ∂(bernoulliMeasure (1 : ℝ) 0 0)) = 1 := by
  rw [integral_bernoulli_squared_error]; norm_num

example : (∫ y, (y - 1 / 3) ^ 2 ∂(bernoulliMeasure (1 : ℝ) 0 1)) = 4 / 9 := by
  rw [integral_bernoulli_squared_error]; norm_num

example : brierLoss ![1 - (2 : ℝ) / 3, 2 / 3] 1 = 2 / 9 ∧
    brierLoss ![1 - (2 : ℝ) / 3, 2 / 3] 0 = 8 / 9 := by
  constructor <;> rw [brierLoss_binary] <;> norm_num

example : IsStrictlyProper (Fin 2) (fun q i => 7 * (-brierLoss q i) + (i : ℝ)) :=
  (isStrictlyProper_neg_brierLoss (Fin 2)).affine (by norm_num) _

example : IsProper (Fin 2) (fun q i => 0 * (-brierLoss q i) + (i : ℝ)) :=
  (isStrictlyProper_neg_brierLoss (Fin 2)).1.affine (by norm_num) _

example : brierLoss ![(3 : ℝ) / 4, 1 / 4] 1 = 9 / 8 := by
  norm_num [brierLoss, Fin.sum_univ_two]

example : brierLoss ![(1 : ℝ) / 2, 1 / 3, 1 / 6] 2 = 19 / 18 := by
  norm_num [brierLoss, Fin.sum_univ_three]

example : (∑ i, (![(1 : ℝ) / 2, 1 / 3, 1 / 6] i) *
      brierLoss ![(1 : ℝ) / 6, 1 / 2, 1 / 3] i) -
    (∑ i, (![(1 : ℝ) / 2, 1 / 3, 1 / 6] i) *
      brierLoss ![(1 : ℝ) / 2, 1 / 3, 1 / 6] i) = 1 / 6 := by
  rw [brierLoss_regret]
  · norm_num [Fin.sum_univ_three]
  · exact (MathlibExt.GameTheory.Regret.isSimplex_iff _).mpr
      ⟨fun i => by fin_cases i <;> norm_num, by norm_num [Fin.sum_univ_three]⟩

example : expectedScore (Fin 3) (fun _ i => ![(2 : ℝ), -1, 4] i)
    ![(1 : ℝ) / 2, 1 / 3, 1 / 6] (fun _ => 1 / 3) = 4 / 3 := by
  norm_num [expectedScore, Fin.sum_univ_three]

example : ¬ MathlibExt.GameTheory.Regret.IsSimplex ![(-1 : ℝ), 2] := by
  intro h
  have h0 := ((MathlibExt.GameTheory.Regret.isSimplex_iff _).mp h).1 0
  norm_num at h0

example : ¬ IsStrictlyProper (Fin 2) (fun _ _ => 0) := by
  intro h
  let p : Fin 2 → ℝ := ![0, 1]
  let q : Fin 2 → ℝ := ![1, 0]
  have hp : MathlibExt.GameTheory.Regret.IsSimplex p :=
    (MathlibExt.GameTheory.Regret.isSimplex_iff _).mpr
      ⟨fun i => by fin_cases i <;> norm_num [p], by norm_num [p, Fin.sum_univ_two]⟩
  have hq : MathlibExt.GameTheory.Regret.IsSimplex q :=
    (MathlibExt.GameTheory.Regret.isSimplex_iff _).mpr
      ⟨fun i => by fin_cases i <;> norm_num [q], by norm_num [q, Fin.sum_univ_two]⟩
  have eq := congrFun (h.2 p q hp hq (by simp [expectedScore])) 0
  norm_num [p, q] at eq
