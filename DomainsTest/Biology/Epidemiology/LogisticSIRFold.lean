/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.LogisticSIRFold
import Mathlib.Tactic.NormNum

/-! # Regression examples at and on either side of the logistic SIR fold -/

open WantedExt.Biology.Epidemiology.LogisticSIRDoubleZeroBifurcationWanted

private noncomputable def model : Params :=
  ⟨4, 3, 1, 1, 1, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

-- At birth rate eight the fold is at one half. Both branches exist below it.
example : E₀ model 8 (3 / 8) ≠ E₁ model 8 (3 / 8) ∧
    polynomialField model 8 2 (3 / 8) (E₀ model 8 (3 / 8)) = 0 ∧
    polynomialField model 8 2 (3 / 8) (E₁ model 8 (3 / 8)) = 0 := by
  exact (vaccination_saddle_node model (by norm_num : (0 : ℝ) < 8)).1 _
    (by norm_num) (by norm_num [pSN, model])

example : E₂ model 8 2 (1 / 2) = (2, 0) ∧ J model 8 2 (1 / 2) ≠ 0 ∧
    J model 8 2 (1 / 2) * J model 8 2 (1 / 2) = 0 ∧
    (J model 8 2 (1 / 2)).charpoly = Polynomial.X ^ 2 := by
  have hs : pSN model 8 = 1 / 2 := by norm_num [pSN, model]
  rw [← hs]
  simpa only [show model.A / 2 = 2 by norm_num [model]] using
    vaccination_double_zero model (by norm_num : (0 : ℝ) < 8)

example : ¬ ∃ S : ℝ, 0 < S ∧ polynomialField model 8 3 (3 / 4) (S, 0) = 0 := by
  exact (vaccination_saddle_node model (by norm_num : (0 : ℝ) < 8)).2.2.2.1 _ _
    (by norm_num) (by norm_num [pSN, model])

-- At r = 4 the endemic threshold is 3/8, strictly below the fold.
example : 0 < (E₂ model 8 4 (1 / 4)).1 ∧ 0 < (E₂ model 8 4 (1 / 4)).2 := by
  apply (vaccination_equilibria model (by norm_num) (by norm_num) (by norm_num)).2.1.mpr
  norm_num [pT, model]

example : ¬ (0 < (E₂ model 8 4 (3 / 8)).1 ∧ 0 < (E₂ model 8 4 (3 / 8)).2) := by
  rw [(vaccination_equilibria model (m := 8) (r := 4) (p := 3 / 8)
    (by norm_num) (by norm_num) (by norm_num)).2.1]
  norm_num [pT, model]

example : extendedField model 8 3 (3 / 4) (0, 0) = 0 ∧
    polynomialField model 8 3 (3 / 4) (0, 0) ≠ 0 := by
  norm_num [extendedField, polynomialField, Prod.mk_eq_zero]
