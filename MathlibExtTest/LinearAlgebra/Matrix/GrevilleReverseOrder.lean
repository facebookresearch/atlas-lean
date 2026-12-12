/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.GrevilleReverseOrder
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Tests of both obstructions to the reverse-order law -/

open Matrix LinearMap

namespace GrevilleTests

private abbrev A : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 0, 1]
private abbrev B : Matrix (Fin 2) (Fin 1) ℝ := !![1; 0]

-- The first Gram condition fails: AᵀAB has a nonzero second row but B does not.
private lemma obstruction : ¬range (Aᵀ * A * B).mulVecLin ≤ range B.mulVecLin := by
  intro le
  obtain ⟨v, hv⟩ := le (mem_range_self (Aᵀ * A * B).mulVecLin (fun _ ↦ 1))
  have bad := congrFun hv 1
  norm_num [mulVec, dotProduct, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two,
    Fin.sum_univ_one, A, B] at bad

private lemma other : range (B * Bᵀ * Aᵀ).mulVecLin ≤ range Aᵀ.mulVecLin := by
  have full : IsUnit Aᵀ := (isUnit_iff_isUnit_det _).mpr
    (by norm_num [det_transpose, A, det_fin_two])
  have ht : range Aᵀ.mulVecLin = ⊤ := range_eq_top.mpr (mulVec_surjective_iff_isUnit.mpr full)
  rw [ht]; exact le_top

-- For the transposed pair the failed and satisfied inclusions are interchanged.
example : (A * B).moorePenrose ≠ B.moorePenrose * A.moorePenrose ∧
    (Bᵀ * Aᵀ).moorePenrose ≠ Aᵀ.moorePenrose * Bᵀ.moorePenrose ∧
    range (B * Bᵀ * Aᵀ).mulVecLin ≤ range Aᵀ.mulVecLin := by
  refine ⟨fun h ↦ obstruction ((moorePenrose_mul_eq_reverse_iff A B).mp h).1, ?_, other⟩
  intro h; apply obstruction
  simpa only [transpose_transpose] using ((moorePenrose_mul_eq_reverse_iff Bᵀ Aᵀ).mp h).2

-- Both factors can fail to have full rank. Their nonzero product still satisfies the law.
example : let R : Matrix (Fin 2) (Fin 2) ℝ := !![2, 0; 0, 0]
    let S : Matrix (Fin 2) (Fin 3) ℝ := !![3, 0, 1; 0, 0, 0]
    (R * S).moorePenrose = S.moorePenrose * R.moorePenrose ∧ (R * S) 0 0 = 6 := by
  intro R S
  have e : Rᵀ * R * S = (4 : ℝ) • S := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [R, S, Matrix.mul_apply, Fin.sum_univ_two]
  have f : S * Sᵀ * Rᵀ = (10 : ℝ) • Rᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [R, S, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three,
        vecHead, vecTail, Function.swap]
  constructor
  · apply (moorePenrose_mul_eq_reverse_iff R S).mpr
    constructor
    · rw [e]; rintro _ ⟨v, rfl⟩; exact ⟨(4 : ℝ) • v, by simp⟩
    · rw [f]; rintro _ ⟨v, rfl⟩; exact ⟨(10 : ℝ) • v, by simp⟩
  · norm_num [R, S, Matrix.mul_apply, Fin.sum_univ_two]

end GrevilleTests
