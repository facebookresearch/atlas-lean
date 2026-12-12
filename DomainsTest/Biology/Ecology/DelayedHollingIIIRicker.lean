/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.DelayedHollingIIIRicker
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Tests for the delayed Holling III–Ricker model

The parameters `r = 1`, `K = 4`, `a = 1`, `γ = 10`, `β = 9/2` and `N = 1 / (12 log 2)` have the
positive equilibrium `(3, 1/12)`: the response at `x = 3` is `9`, so the equilibrium equations read
`(1/4) 3 - 9 / 12 = 0` and `-(9/2)/12 + 9 / 12 e^{-log 2} = 0`. The equilibrium satisfies the
hypotheses (H2), (H3), (H4) and `2 p + n² - m² < 0`, so that the hypotheses of the absolute
stability of the positive equilibrium are satisfiable, and (H1) fails there.
-/

namespace DomainsTest.Biology.Ecology.DelayedHollingIIIRicker

open Domains.Biology.Ecology.DelayedHollingIIIRicker

/-- The test parameters. -/
noncomputable def ex : Params := ⟨1, 4, 1, 10, 9 / 2, 1 / (12 * Real.log 2)⟩

theorem ex_admissible : ex.Admissible := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [ex] <;> positivity

theorem ex_response : ex.response 3 = 9 := by
  simp only [Params.response, ex]
  norm_num

/-- `(3, 1/12)` is an equilibrium. -/
theorem ex_equilibrium : ex.IsEquilibrium 3 (1 / 12) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.exp (-(1 / 12 : ℝ) / ex.N) = 1 / 2 := by
    have : (-(1 / 12 : ℝ) / ex.N) = -Real.log 2 := by
      simp only [ex]
      field_simp
    rw [this, Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [ex_response]
    simp only [ex]
    norm_num
  · rw [ex_response, h1]
    simp only [ex]
    norm_num

/-- The right-hand side vanishes at the constant state `(3, 1/12)`. -/
example : ex.rhs 0 (3, 1 / 12) (fun _ => (3, 1 / 12)) = 0 := by
  obtain ⟨h1, h2⟩ := ex_equilibrium
  simp only [Params.rhs]
  rw [h1, h2]
  rfl

/-- The equilibrium does not satisfy (H1): a positive equilibrium exists. -/
example : ¬ ex.H1 := by
  simp only [Params.H1, ex]
  norm_num

/-- (H2) and (H3) at the equilibrium. -/
example : ex.H2 3 (1 / 12) ∧ ex.H3 3 (1 / 12) := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · simp only [Params.H2, ex]
    have : (9 : ℝ) / 2 * (1 / 12) / (1 / (12 * Real.log 2)) = 9 / 2 * Real.log 2 := by
      field_simp
    rw [this]
    rw [lt_div_iff₀ (by norm_num)]
    norm_num
    linarith
  · simp only [Params.H3, ex]
    norm_num

/-- (H4) and `2 p + n² - m² < 0` at the equilibrium. -/
example : ex.H4 3 (1 / 12) ∧
    2 * ex.coeffP 3 + ex.coeffN (1 / 12) ^ 2 - ex.coeffM 3 ^ 2 < 0 := by
  have hl0 : 0.6931471803 < Real.log 2 := Real.log_two_gt_d9
  have hl1 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have hy : (1 : ℝ) / 12 / ex.N = Real.log 2 := by
    simp only [ex]
    field_simp
  constructor
  · simp only [Params.H4, Params.coeffQ, Params.coeffP, Params.coeffM, Params.aStar, ex]
    simp only [div_div_eq_mul_div] at hy ⊢
    norm_num at hy ⊢
    nlinarith
  · simp only [Params.coeffP, Params.coeffN, Params.coeffM, ex]
    simp only [div_div_eq_mul_div] at hy ⊢
    norm_num at hy ⊢
    nlinarith

end DomainsTest.Biology.Ecology.DelayedHollingIIIRicker
