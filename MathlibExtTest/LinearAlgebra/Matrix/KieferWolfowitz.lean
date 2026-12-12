/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.KieferWolfowitz
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.LinearAlgebra.Matrix.Diagonal
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open Matrix OptimalDesign

namespace FiniteDesignTest

private abbrev Prob (w : Fin 2 → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
private abbrev Best {d : ℕ} (x : Fin 2 → Fin d → ℝ) (w : Fin 2 → ℝ) :=
  ∀ v, Prob v → (informationMatrix x v).det ≤ (informationMatrix x w).det

private def line : Fin 2 → Fin 1 → ℝ := fun i _ => if i = 0 then 1 else 2
private def point : Fin 2 → ℝ := Pi.single 1 1

private lemma point_prob : Prob point := by
  refine ⟨?_, ?_⟩
  · intro i; fin_cases i <;> norm_num [point, Pi.single_apply]
  · norm_num [point, Fin.sum_univ_two, Pi.single_apply]

private lemma point_info : informationMatrix line point = diagonal (fun _ : Fin 1 => (4 : ℝ)) := by
  ext i j; have : i = j := Subsingleton.elim _ _; subst j
  norm_num [informationMatrix, point, line, Fin.sum_univ_two, Pi.single_apply, Matrix.smul_apply,
    vecMulVec_apply]

private lemma point_unit : IsUnit (informationMatrix line point) := by
  rw [Matrix.isUnit_iff_isUnit_det, point_info, det_diagonal]
  norm_num

private lemma inverse_diagonal {n : ℕ} (v : Fin n → ℝ) (hv : ∀ i, v i ≠ 0) :
    (diagonal v)⁻¹ = diagonal (fun i => (v i)⁻¹) := by
  apply Matrix.inv_eq_right_inv
  rw [diagonal_mul_diagonal]
  simp [hv]

private lemma line_scores (i : Fin 2) : sensitivity line point i = if i = 0 then 1/4 else 1 := by
  rw [sensitivity, point_info, inverse_diagonal _ (by intro _; norm_num)]
  fin_cases i <;> norm_num [line, dotProduct, Matrix.mulVec]

-- The large regressor alone is optimal: equality holds on its support, strictly less off it.
example : Best line point ∧ sensitivity line point 0 < 1 ∧ sensitivity line point 1 = 1 := by
  have hd : Best line point := by
    apply (det_maximal_iff_sensitivity_le point_prob point_unit).mpr
    intro i; rw [line_scores]; split <;> norm_num
  refine ⟨hd, by norm_num [line_scores], ?_⟩
  simpa only [Nat.cast_one] using
    sensitivity_eq_dim_of_pos_weight point_prob point_unit hd (i := 1) (by simp [point])

private def axes (i : Fin 2) : Fin 2 → ℝ := Pi.single i (1 : ℝ)
private noncomputable def balanced : Fin 2 → ℝ := fun _ => 1/2

private lemma axes_info (w : Fin 2 → ℝ) : informationMatrix axes w = diagonal w := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [informationMatrix, axes, Pi.single_apply, diagonal, Matrix.smul_apply, vecMulVec_apply]

private lemma axes_scores (i : Fin 2) : sensitivity axes balanced i = (balanced i)⁻¹ := by
  rw [sensitivity, axes_info, inverse_diagonal _ (by intro _; norm_num [balanced])]
  fin_cases i <;> simp [axes, dotProduct, Matrix.mulVec, Pi.single_apply, diagonal]

private lemma balanced_prob : Prob balanced := by
  constructor
  · intro _; norm_num [balanced]
  · norm_num [balanced, Fin.sum_univ_two]

private lemma balanced_unit : IsUnit (informationMatrix axes balanced) := by
  rw [Matrix.isUnit_iff_isUnit_det, axes_info, det_diagonal]
  norm_num [balanced, Fin.prod_univ_two]

-- Balanced weights on the two axes minimize maximum sensitivity among nonsingular designs.
example : ∀ v : Fin 2 → ℝ, Prob v → IsUnit (informationMatrix axes v) →
    (⨆ i, sensitivity axes balanced i) ≤ ⨆ i, sensitivity axes v i := by
  have hspan : Submodule.span ℝ (Set.range axes) = ⊤ := by
    have h : axes = ⇑(Pi.basisFun ℝ (Fin 2)) := by
      funext i; exact (Pi.basisFun_apply ℝ (Fin 2) i).symm
    rw [h, Module.Basis.span_eq]
  apply ((kieferWolfowitz axes hspan).2 balanced balanced_prob balanced_unit).mp
  apply (det_maximal_iff_sensitivity_le balanced_prob balanced_unit).mpr
  intro i; norm_num [axes_scores, balanced]

-- A design concentrated on one axis is still a determinant competitor, but it is singular.
example : (informationMatrix axes point).det = 0 ∧ ¬ IsUnit (informationMatrix axes point) := by
  simp [Matrix.isUnit_iff_isUnit_det, axes_info, det_diagonal, Fin.prod_univ_two,
    point, Pi.single_apply]

end FiniteDesignTest
