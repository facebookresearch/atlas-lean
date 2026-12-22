/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.MetzlerDiagonalLyapunov
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.MetzlerDiagonalLyapunov

-- Reducible, with a repeated eigenvalue and a positive row sum: P = I fails.
private def A : Matrix (Fin 2) (Fin 2) ℝ := !![-1, 4; 0, -1]
private lemma met : ∀ i j, i ≠ j → 0 ≤ A i j := by
  intro i j h; fin_cases i <;> fin_cases j <;> norm_num [A] at *

private lemma stable : A.IsHurwitz := by
  intro μ hm; rw [mem_spectrum_iff_isRoot_charpoly, Polynomial.IsRoot.def,
    charpoly_fin_two] at hm
  have root : (μ + 1) ^ 2 = 0 := by
    norm_num [A, Matrix.trace, Fin.sum_univ_two, Matrix.det_fin_two] at hm
    linear_combination hm
  have eq := pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp root
  have mu : μ = -1 := by linear_combination eq
  simp [mu]

example : ¬ (-(Aᵀ + A)).PosDef ∧
    (-(Aᵀ * diagonal ![(1 / 5 : ℝ), 5] + diagonal ![(1 / 5 : ℝ), 5] * A)).PosDef := by
  refine ⟨?_, ?_⟩
  · intro h
    have ne : (![1, 1] : Fin 2 → ℝ) ≠ 0 := by
      intro e; have := congrFun e 0; norm_num at this
    have q := h.dotProduct_mulVec_pos ne
    have tr : Aᵀ = !![(-1 : ℝ), 0; 4, -1] := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    rw [tr] at q
    norm_num [A, dotProduct, mulVec, Fin.sum_univ_two] at q
  · have inv : (-A)⁻¹ = !![(1 : ℝ), 4; 0, 1] := by
      apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    have invt : (-Aᵀ)⁻¹ = !![(1 : ℝ), 0; 4, 1] := by
      apply inv_eq_right_inv; ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [A, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    have h := (stable.resolvent_diagonalLyapunov met).2.2.2
    have w : (fun i ↦ ((-Aᵀ)⁻¹ *ᵥ (1 : Fin 2 → ℝ)) i / ((-A)⁻¹ *ᵥ 1) i) = ![1 / 5, 5] := by
      rw [inv, invt]; ext i; fin_cases i <;> norm_num [mulVec, dotProduct, Fin.sum_univ_two]
    simpa only [w] using h

-- The strict inequality is essential: the zero scalar matrix has no strict certificate.
example : ¬ ∃ p : Unit → ℝ, (∀ i, 0 < p i) ∧
    (-((0 : Matrix Unit Unit ℝ)ᵀ * diagonal p + diagonal p * 0)).PosDef := by
  intro h
  have hu := (isHurwitz_iff_exists_diagonalLyapunov (0 : Matrix Unit Unit ℝ)
    (fun _ _ _ ↦ le_rfl)).mpr h
  have spec : 0 ∈ spectrum ℂ ((0 : Matrix Unit Unit ℝ).map (algebraMap ℝ ℂ)) := by simp
  exact (lt_irrefl 0) (hu 0 spec)

end MathlibExtTest.LinearAlgebra.Matrix.MetzlerDiagonalLyapunov
