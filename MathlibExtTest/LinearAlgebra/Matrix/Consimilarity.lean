/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Consimilarity
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.Consimilarity

-- The scalars 1 and -1 are not similar, but they are consimilar: their conjugate products agree.
example : let M := Matrix (Fin 1) (Fin 1) ℂ
    (∃ S : Mˣ, (-1 : M) = (↑S⁻¹ : M) * (1 : M) * S.val.map (starRingEnd ℂ)) ∧
      ¬ ∃ P : Mˣ, (↑P⁻¹ : M) * (1 : M) * P.val = -1 := by
  dsimp only
  constructor
  · apply (consimilar_iff_similar_conjugateProducts (1 : (Matrix (Fin 1) (Fin 1) ℂ)ˣ) (-1)).mpr
    refine ⟨1, ?_⟩; simp [Matrix.map_neg, Matrix.map_one]
  · rintro ⟨P, h⟩; simp only [mul_one, Units.inv_mul] at h
    have e := congrFun (congrFun h 0) 0
    norm_num at e

private abbrev M₂ := Matrix (Fin 2) (Fin 2) ℂ
private def shear : M₂ := !![1, Complex.I; 0, 1]

-- Entrywise conjugation cannot be replaced by the adjoint. This nonreal upper triangular
-- matrix has inverse equal to its conjugate, but is not unitary.
example : shear * shearᴴ ≠ 1 ∧
    ∃ S : M₂ˣ, shear = (↑S⁻¹ : M₂) * (1 : M₂) * S.val.map (starRingEnd ℂ) := by
  have prod : shear * shear.map (starRingEnd ℂ) = 1 := by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [shear, Matrix.map_apply, Complex.conj_I]
  have hb : IsUnit shear := ⟨⟨shear, shear.map (starRingEnd ℂ), prod, by
    apply Matrix.ext; intro i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [shear, Matrix.map_apply, Complex.conj_I]⟩, rfl⟩
  constructor
  · intro h; have e := congrFun (congrFun h 0) 0
    change (shear * shearᴴ) 0 0 = 1 at e
    rw [Matrix.mul_apply, Fin.sum_univ_two] at e
    norm_num [shear, conjTranspose_apply, Complex.star_def, Complex.I_mul_I] at e
  · apply (consimilar_iff_similar_conjugateProducts (1 : M₂ˣ) hb.unit).mpr
    refine ⟨1, ?_⟩; simpa [Matrix.map_one] using prod.symm

-- Derived counterexample outside the nonsingular theorem: both products are zero, but the
-- nonzero nilpotent matrix cannot be obtained from the zero matrix by a change of basis.
example : let M := Matrix (Fin 2) (Fin 2) ℂ; let N : M := !![0, 1; 0, 0]
    (∃ P : Mˣ, (↑P⁻¹ : M) * (0 * (0 : M).map (starRingEnd ℂ)) * P.val =
      N * N.map (starRingEnd ℂ)) ∧
    ¬ ∃ S : Mˣ, N = (↑S⁻¹ : M) * (0 : M) * S.val.map (starRingEnd ℂ) := by
  dsimp only
  constructor
  · refine ⟨1, ?_⟩
    simp only [zero_mul, mul_zero]; apply Matrix.ext; intro i j
    rw [Matrix.mul_apply]; fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two]
  · rintro ⟨S, h⟩; simp only [mul_zero, zero_mul] at h
    have e := congrFun (congrFun h 0) 1
    norm_num at e

end MathlibExtTest.LinearAlgebra.Matrix.Consimilarity
