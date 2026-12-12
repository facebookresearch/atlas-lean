/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.OppenheimSchurDeterminant
import Mathlib.LinearAlgebra.Matrix.Hadamard
import Mathlib.Tactic

/-! # Exact tests for the Oppenheim–Schur determinant refinement

The order-three pair separates the refined bound from both one-sided bounds.
The order-two pair attains equality with a singular factor and nonzero Schur determinant.
-/

open Matrix
open scoped ComplexOrder

namespace OppenheimSchurExamples

noncomputable section

/- The outer product `w wᴴ`, a Gram matrix of rank at most one. -/
private def gram {n : ℕ} (w : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ := vecMulVec w (star w)

private lemma gram_posSemidef {n : ℕ} (w : Fin n → ℂ) : (gram w).PosSemidef :=
  posSemidef_vecMulVec_self_star w

private lemma gram_apply {n : ℕ} (w : Fin n → ℂ) (i j : Fin n) :
    gram w i j = w i * star (w j) := rfl

/- The identity plus the Gram matrix of `(1, 1, 1)`. -/
private def A : Matrix (Fin 3) (Fin 3) ℂ := 1 + gram (fun _ ↦ 1)

/- The identity plus the Gram matrix of `(1, i, 1)`. -/
private def B : Matrix (Fin 3) (Fin 3) ℂ := 1 + gram ![1, Complex.I, 1]

private lemma A_posSemidef : A.PosSemidef := PosSemidef.one.add (gram_posSemidef _)

private lemma B_posSemidef : B.PosSemidef := PosSemidef.one.add (gram_posSemidef _)

/- The complex phase is visible in an off-diagonal entry. -/
private lemma B_one_zero : B 1 0 = Complex.I := by
  norm_num [B, add_apply, one_apply, gram_apply]

private lemma det_A : A.det = 4 := by
  norm_num [det_fin_three, A, add_apply, one_apply, gram_apply]

private lemma det_B : B.det = 4 := by
  norm_num [det_fin_three, B, add_apply, one_apply, gram_apply, Complex.star_def,
    Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private lemma diagProd_A : (∏ i, A i i) = 8 := by
  norm_num [Fin.prod_univ_succ, A, add_apply, one_apply, gram_apply]

private lemma diagProd_B : (∏ i, B i i) = 8 := by
  norm_num [Fin.prod_univ_succ, B, add_apply, one_apply, gram_apply, Complex.star_def]

private lemma det_hadamard : (A ⊙ B).det = 54 := by
  norm_num [det_fin_three, hadamard_apply, A, B, add_apply, one_apply, gram_apply,
    Complex.star_def, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

private lemma det_product : (A * B).det = 16 := by
  norm_num [det_mul, det_A, det_B]

/- Exact thresholds for the two one-sided inequalities and the refinement, respectively. -/
private lemma thresholds :
    A.det * (∏ i, B i i) = 32 ∧ B.det * (∏ i, A i i) = 32 ∧
    A.det * (∏ i, B i i) + B.det * (∏ i, A i i) - (A * B).det = 48 := by
  norm_num [det_A, det_B, diagProd_A, diagProd_B, det_product]

/- The slack is six, in the additive form used by the refinement. -/
private lemma gap :
    (A ⊙ B).det + (A * B).det - (A.det * (∏ i, B i i) + B.det * (∏ i, A i i)) = 6 := by
  norm_num [det_hadamard, det_product, det_A, det_B, diagProd_A, diagProd_B]

/- Removing the ordinary product determinant gives a false inequality. -/
private lemma not_without_product :
    ¬ A.det * (∏ i, B i i) + B.det * (∏ i, A i i) ≤ (A ⊙ B).det := by
  rw [thresholds.1, thresholds.2.1, det_hadamard]
  norm_num [Complex.le_def]

/- The additive refinement holds strictly, independently of the main theorem. -/
private lemma strict_refinement :
    A.det * (∏ i, B i i) + B.det * (∏ i, A i i) < (A ⊙ B).det + (A * B).det := by
  rw [thresholds.1, thresholds.2.1, det_hadamard, det_product]
  norm_num [Complex.lt_def]

-- Apply the public theorem to the two Gram witnesses and evaluate the result.
example : (32 : ℂ) + 32 ≤ 54 + 16 := by
  simpa only [thresholds.1, thresholds.2.1, det_hadamard, det_product] using
    A_posSemidef.oppenheim_schur_det_hadamard B_posSemidef

section Singular

/- A singular complex Gram matrix with unit diagonal. -/
private def S : Matrix (Fin 2) (Fin 2) ℂ := gram ![1, Complex.I]

/- A nonsingular partner with nonzero off-diagonal entries. -/
private def T : Matrix (Fin 2) (Fin 2) ℂ := 1 + gram (fun _ ↦ 1)

private lemma S_posSemidef : S.PosSemidef := gram_posSemidef _

private lemma T_posSemidef : T.PosSemidef := PosSemidef.one.add (gram_posSemidef _)

private lemma det_S : S.det = 0 := by
  norm_num [det_fin_two, S, gram_apply, Complex.star_def]

private lemma det_T : T.det = 3 := by
  norm_num [det_fin_two, T, add_apply, one_apply, gram_apply]

private lemma singular_det_hadamard : (S ⊙ T).det = 3 := by
  norm_num [det_fin_two, hadamard_apply, S, T, gram_apply, add_apply, one_apply,
    Complex.star_def, Complex.ext_iff, Complex.mul_re, Complex.mul_im]

/- Equality is attained with both sides equal to three, not merely zero. -/
private lemma singular_equality :
    S.det * (∏ i, T i i) + T.det * (∏ i, S i i) = (S ⊙ T).det + (S * T).det := by
  rw [det_mul, det_S, det_T, singular_det_hadamard]
  norm_num [Fin.prod_univ_succ, S, gram_apply, Complex.star_def]

example : S.det * (∏ i, T i i) + T.det * (∏ i, S i i) ≤ (S ⊙ T).det + (S * T).det :=
  S_posSemidef.oppenheim_schur_det_hadamard T_posSemidef

end Singular

-- The empty index type contributes one to each determinant and each diagonal product.
example (M N : Matrix (Fin 0) (Fin 0) ℂ) :
    M.det * (∏ i, N i i) + N.det * (∏ i, M i i) = 2 ∧ (M ⊙ N).det + (M * N).det = 2 := by
  simp; norm_num

end

end OppenheimSchurExamples
