/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.ContractiveCompletion
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped Matrix.Norms.L2Operator

namespace MathlibExtTest.Analysis.Matrix.ContractiveCompletion

private noncomputable abbrev A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 3 / 5]
private noncomputable abbrev B : Matrix (Fin 2) (Fin 1) ℂ := of fun i _ ↦ ![0, 4 / 5] i
private noncomputable abbrev C : Matrix (Fin 1) (Fin 2) ℂ := Bᴴ

-- Both prescribed slices have norm one. The common block has a singular defect, and filling
-- the missing corner by zero does not give a contraction.
example : (∃ X : Matrix (Fin 1) (Fin 1) ℂ, ‖fromBlocks A B C X‖ ≤ 1) ∧
    ¬ ‖fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℂ)‖ ≤ 1 := by
  let R := fromCols A B
  let S := fromRows A C
  have adj : Sᴴ = R := by
    rw [show S = fromRows A C from rfl, conjTranspose_fromRows_eq_fromCols_conjTranspose]
    have a : Aᴴ = A := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A, conjTranspose_apply]
    simp [R, a, C]
  have sg : Sᴴ * S = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [S, A, B, C, Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_two,
        conjTranspose_apply, Matrix.one_apply, map_ofNat]
  have sn : ‖S‖ = 1 := by
    have h := congrArg norm sg; rw [l2_opNorm_conjTranspose_mul_self, norm_one] at h
    nlinarith [norm_nonneg S]
  refine ⟨(exists_contractive_fromBlocks_iff A B C).mpr ⟨?_, sn.le⟩, ?_⟩
  · change ‖R‖ ≤ 1; rw [← adj, l2_opNorm_conjTranspose, sn]
  · intro h
    let Z := fromBlocks A B C (0 : Matrix (Fin 1) (Fin 1) ℂ)
    let x : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1) := WithLp.toLp 2 (Sum.elim ![0, 1] ![1])
    let y := WithLp.toLp 2 (Z *ᵥ x.ofLp)
    have eq (v : EuclideanSpace ℂ (Fin 2 ⊕ Fin 1)) :
        ‖v‖ ^ 2 = ‖v (.inl 0)‖ ^ 2 + ‖v (.inl 1)‖ ^ 2 + ‖v (.inr 0)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fintype.sum_sum_type, Fin.sum_univ_two]
    have hx : ‖x‖ ^ 2 = 2 := by rw [eq]; norm_num [x]
    have hy : ‖y‖ ^ 2 = 13 / 5 := by
      rw [eq]; norm_num [y, Z, A, B, C, x, mulVec, dotProduct, Fintype.sum_sum_type,
        Fin.sum_univ_two, conjTranspose_apply, ← Complex.ofReal_div, ← Complex.ofReal_add]
    have bound : ‖y‖ ≤ ‖x‖ := (Z.l2_opNorm_mulVec x).trans
      ((mul_le_mul_of_nonneg_right h (norm_nonneg x)).trans_eq (one_mul _))
    nlinarith [mul_self_le_mul_self (norm_nonneg y) bound]

-- The left column alone is not sufficient: doubling the identity in the top right is impossible.
example : ¬ ∃ X : Matrix (Fin 2) (Fin 2) ℂ, ‖fromBlocks (0 : Matrix (Fin 2) (Fin 2) ℂ)
    ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) (0 : Matrix (Fin 2) (Fin 2) ℂ) X‖ ≤ 1 := by
  rintro ⟨X, h⟩
  have b := ((exists_contractive_fromBlocks_iff _ _ _).mp ⟨X, h⟩).1
  let J : Matrix (Fin 2 ⊕ Fin 2) (Fin 2) ℂ := fromRows 0 1
  have jg : Jᴴ * J = 1 := by simp [J, conjTranspose_fromRows_eq_fromCols_conjTranspose,
    fromCols_mul_fromRows]
  have jn : ‖J‖ ≤ 1 := by
    have e := congrArg norm jg; rw [l2_opNorm_conjTranspose_mul_self, norm_one] at e
    nlinarith [sq_nonneg (‖J‖ - 1)]
  have bad := l2_opNorm_mul (fromCols (0 : Matrix (Fin 2) (Fin 2) ℂ)
    ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) J
  have prod : fromCols (0 : Matrix (Fin 2) (Fin 2) ℂ) ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))
      * J = (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [show J = fromRows 0 1 from rfl, fromCols_mul_fromRows]; simp
  rw [prod, norm_smul, norm_one, mul_one] at bad
  have e := bad.trans (mul_le_mul b jn (norm_nonneg J) zero_le_one)
  norm_num at e

end MathlibExtTest.Analysis.Matrix.ContractiveCompletion
