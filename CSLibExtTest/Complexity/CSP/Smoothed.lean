/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all CSLibExt.Complexity.CSP.SmoothedSoS
import Mathlib.Tactic.NormNum

/-! # Tests for signed scopes, smoothing probabilities, and the CSP objective -/

namespace CSLibExtTest.SmoothedCSP

open BooleanCube Cslib.Complexity.BooleanCSP
open scoped ENNReal NNReal

private def mixed : Cslib.Complexity.BooleanCSP.Instance 1 1 2 where
  scopes := fun _ ↦ Function.Embedding.refl _
  signs := fun c _ ↦ decide (c.val = 0)

private def acceptsPositive (y : BoolCube 1) : Bool := y 0

-- The same scope can occur with two different signs. The negative sign flips the input.
example : mixed.inputs (fun _ ↦ true) 0 0 = true := rfl
example : mixed.inputs (fun _ ↦ true) 1 0 = false := rfl

example : mixed.score acceptsPositive (fun _ ↦ true) = (1 / 2 : ℝ) := by
  norm_num [Cslib.Complexity.BooleanCSP.Instance.score, Fin.sum_univ_two, acceptsPositive, mixed,
    Cslib.Complexity.BooleanCSP.Instance.inputs]

-- A rerandomization probability of one half gives flip probability one quarter, not one half.
example : resetSign ⟨1 / 2, by norm_num⟩ true false = (1 / 4 : ℝ≥0∞) := by
  norm_num [resetSign]

example : resetSign ⟨0, by simp⟩ false true = 0 := by simp [resetSign]
example : resetSign ⟨1, by simp⟩ false true = (1 / 2 : ℝ≥0∞) := by norm_num [resetSign]

-- The introductory one-percent flip model uses a two-percent reset probability.
example : resetSign ⟨1 / 50, div_le_self (by simp) (by exact_mod_cast (by decide : 1 ≤ 50))⟩
    true false = (1 / 100 : ℝ≥0∞) := by
  norm_num [resetSign]

-- The polynomial also counts the two occurrences separately and handles the negative sign.
example : MvPolynomial.eval (fun _ ↦ (1 : ℝ)) (mixed.objective acceptsPositive) = (1 / 2 : ℝ) := by
  rw [show (fun _ : Fin 1 ↦ (1 : ℝ)) = fun i ↦ cubeVal ((fun _ : Fin 1 ↦ true) i) from rfl,
    mixed.eval_objective]
  norm_num [Cslib.Complexity.BooleanCSP.Instance.score, Fin.sum_univ_two, acceptsPositive, mixed,
    Cslib.Complexity.BooleanCSP.Instance.inputs]

end CSLibExtTest.SmoothedCSP
