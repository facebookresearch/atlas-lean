/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Convex.SDPPathology
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic

/-!
# Tests for the semidefinite programming pathologies
-/

open Matrix MathlibExt.Analysis.Convex.SDPPathology

-- The approximate solution at `ε = 1/2` is `[[1/2, 1/2], [1/2, 1/2]]`, with `𝒜 = (1/2, 1)`.
example : approxFeasible (1 / 2) = !![1 / 2, 1 / 2; 1 / 2, 1 / 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [approxFeasible]
example : constraintMap (approxFeasible (1 / 2)) = (1 / 2, 1) :=
  (approxFeasible_spec (by norm_num)).2

-- The adjoint identity at a concrete symmetric matrix and multiplier:
-- `⟨𝒜 X, y⟩ = 3·2 + 2·5·7 = 76`.
example : (constraintMap !![3, 5; 5, 4]).1 * 2 + (constraintMap !![3, 5; 5, 4]).2 * 7 =
    ∑ i, ∑ j, (!![3, 5; 5, 4] : Matrix (Fin 2) (Fin 2) ℝ) i j * adjointMap (2, 7) i j :=
  inner_constraintMap (by ext i j; fin_cases i <;> fin_cases j <;> rfl) (2, 7)

-- Multipliers with `−𝒜^* y ⪰ 0` exist (e.g. `y = (−1, 0)`), but all have `⟨b, y⟩ = 0`.
example : (-adjointMap (-1, 0)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [adjointMap]
  · have e : star x ⬝ᵥ ((-adjointMap (-1, 0)) *ᵥ x) = x 0 * x 0 := by
      simp [adjointMap, dotProduct, mulVec, Fin.sum_univ_two]
    rw [e]; exact mul_self_nonneg _
example : ¬ (-adjointMap (0, 1)).PosSemidef := fun h => by
  have := farkas_value_eq_zero h
  norm_num at this

-- The dual feasible set is not a single point: `y = (−5, 0)` gives `S = diag(5, 1, 0) ⪰ 0`.
example : (dualSlack (-5, 0)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [dualSlack]
  · have e : star x ⬝ᵥ (dualSlack (-5, 0) *ᵥ x) = 5 * (x 0 * x 0) + x 1 * x 1 := by
      simp [dualSlack, dotProduct, mulVec, Fin.sum_univ_three]; ring
    rw [e]; nlinarith [mul_self_nonneg (x 0), mul_self_nonneg (x 1)]

-- A positive dual objective is infeasible: `y = (0, 1/2)` has `S(y) ⋡ 0`.
example : ¬ (dualSlack (0, 1 / 2)).PosSemidef := fun h => by
  have := dual_isGreatest.2 ⟨(0, 1 / 2), h, rfl⟩
  norm_num at this

-- The primal is never below one: a candidate with `X₂₂ = 1/2` is infeasible.
example (X : Matrix (Fin 3) (Fin 3) ℝ) (hX : PrimalFeasible X) : X 1 1 ≠ 1 / 2 := fun h => by
  have := primal_isLeast.2 ⟨X, hX, h⟩
  norm_num at this

-- A noncoincident `ε = 1/4`: `X_ε = [[1/4, 1/2], [1/2, 1]]`, so the reciprocal diagonal entry
-- `1/(4ε) = 1` differs from the other entries.
example : approxFeasible (1 / 4) = !![1 / 4, 1 / 2; 1 / 2, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [approxFeasible]

-- The kernel lemma on a concrete matrix: `diag(0, 1)` has zero first row and column.
example : (diagonal ![(0 : ℝ), 1]) 1 0 = 0 :=
  apply_eq_zero_of_diag_eq_zero (PosSemidef.diagonal (fun i => by fin_cases i <;> norm_num))
    (by simp) 1
