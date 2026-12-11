/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.UnitaryBlockCompletion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests for scaled unitary and Hadamard block completion -/

open Matrix Complex

-- A nonreal upper-left corner at order two admits a Hadamard completion.
example : ∃ D : Matrix (Fin 1) (Fin 1) ℂ,
    (fromBlocks (I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 1 D).IsHadamard := by
  apply (exists_isHadamard_fromBlocks_iff (I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) 1 1
    (by simp) ?_ ?_ ?_).mpr
  · intro i j; fin_cases i; fin_cases j; simp
  · intro i j; fin_cases i; fin_cases j; simp
  · simp [conjTranspose_smul, smul_smul, two_smul]
  · simp [conjTranspose_smul, smul_smul, two_smul]

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ
private def A : M := !![1, 1, 1; 1, -1, I; 1, I, -1]
private def B : M := !![1, 1, 1; 1, -1, -I; -1, 1, -I]
private def C : M := !![1, 1, -I; 1, -1, -I; 1, -I, I]

-- The lower right block forced by row orthogonality has a zero in its top right corner.
private noncomputable def E : M := (1 / 2 : ℂ) •
  !![-1 + I, -3 + I, 0; 1 + I, 1 - I, -2 + 2 * I; -2 - 2 * I, 0, 2 * I]

private lemma invB : IsUnit B.det := by
  rw [isUnit_iff_ne_zero, det_fin_three]; norm_num [B, Complex.ext_iff, mul_re, mul_im]

local macro "entries" : tactic => `(tactic|
  (ext i j; fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.conjTranspose_apply, Matrix.smul_apply] <;>
    norm_num [A, B, C, E, Fin.sum_univ_three, Matrix.one_apply, Complex.ext_iff,
      Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, Complex.sub_re,
      Complex.sub_im, Matrix.conjTranspose_apply]))

private lemma topRows : A * Aᴴ + B * Bᴴ = (6 : ℂ) • 1 := by entries
private lemma leftCols : Aᴴ * A + Cᴴ * C = (6 : ℂ) • 1 := by entries

private lemma forced : E = -(C * Aᴴ) * B⁻¹ᴴ := by
  have h : E * Bᴴ = -(C * Aᴴ) := by entries
  have hc : Bᴴ * B⁻¹ᴴ = 1 := by rw [← conjTranspose_mul, B.nonsing_inv_mul invB, conjTranspose_one]
  simpa only [Matrix.mul_assoc, hc, Matrix.mul_one] using congrArg (· * B⁻¹ᴴ) h

-- Both Gram matrices are exactly 6I, but there is no Hadamard completion of these
-- three unit-entry blocks. It is important to test the entry condition, not just the Grams.
example : let U := fromBlocks A B C E
    (U * Uᴴ = (6 : ℂ) • 1 ∧ Uᴴ * U = (6 : ℂ) • 1) ∧
      ¬ ∃ D, (fromBlocks A B C D).IsHadamard := by
  refine ⟨(scaled_unitary_fromBlocks_iff _ _ _ _ 6 (by norm_num) invB topRows leftCols).mpr forced,
    ?_⟩
  intro hex
  have test := (exists_isHadamard_fromBlocks_iff A B C invB (by
    intro i j; fin_cases i <;> fin_cases j <;> simp [A, B, C])
    (by norm_num; exact topRows) (by norm_num; exact leftCols)).mp hex 0 2
  rw [← forced] at test
  norm_num [E] at test
