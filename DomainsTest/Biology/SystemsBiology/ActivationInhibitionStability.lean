/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.ActivationInhibitionStability
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases

open Matrix Biology.ActivationInhibition

private abbrev State := Fin 2 → ℝ
private noncomputable def F : State →L[ℝ] ℝ := ContinuousLinearMap.proj 1
private noncomputable def G : State →L[ℝ] ℝ := -ContinuousLinearMap.proj 0

-- The counterexample meets both the spectral and quadratic hypotheses at the nominal input.
private theorem example_matrix : jacobian 1 1 F G = !![-1, 1; -1, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [jacobian, F, G]

example : (jacobian 1 1 F G).trace = -2 ∧ (jacobian 1 1 F G).det = 2 := by
  rw [example_matrix]
  norm_num [Matrix.trace, Matrix.det_fin_two, Fin.sum_univ_two]

example : (-((jacobian 1 1 F G)ᵀ * 1 + 1 * jacobian 1 1 F G +
    (2 * (1 / 2 : ℝ)) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
  convert (Matrix.PosDef.one : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef) using 1
  rw [example_matrix]
  have ht : (!![-1, 1; -1, -1] : Matrix (Fin 2) (Fin 2) ℝ)ᵀ = !![-1, -1; 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [ht]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.one_apply]

-- At the original initial state a genuinely displaced input already has a nonzero vector field.
example {ε : ℝ} (h : ε ≠ 0) :
    field 1 1 (fun z => z 1) (fun z => -z 0) ![1, 3 + 2 * ε] ![2, 1] ≠ 0 := by
  intro he
  have hx := (field_eq_zero_iff.1 he).2
  simp at hx
  exact h (by linarith)
