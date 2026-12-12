/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.LeastPSDInterpolant
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix
open scoped MatrixOrder ComplexOrder

namespace MathlibExtTest.LinearAlgebra.Matrix.LeastPSDInterpolant

-- With zero cross matrix, the kernel condition forces Y = 0. Merely requiring the cross matrix
-- to be PSD misses this obstruction, even when X and Y are nonzero and columnwise orthogonal.
example {K m n : Type*} [RCLike K] [Fintype m] [Fintype n] {X Y : Matrix m n K}
    (h : Xᴴ * Y = 0) : (∃ T : Matrix m m K, T.PosSemidef ∧ T * X = Y) ↔ Y = 0 := by
  rw [exists_posSemidef_mul_eq_iff, h]
  constructor
  · rintro ⟨_, hk⟩; apply ext_iff_mulVec.mpr; intro z
    have hz : Y *ᵥ z = 0 := hk (show (0 : Matrix n n K) *ᵥ z = 0 from zero_mulVec _)
    rw [hz, zero_mulVec]
  · rintro rfl; exact ⟨PosSemidef.zero, fun _ _ ↦ zero_mulVec _⟩

-- Every other solution is the least one plus a PSD correction annihilating the input columns;
-- conversely every such correction preserves the interpolation equations.
example {K m n : Type*} [RCLike K] [Fintype m] [Fintype n] [DecidableEq n]
    (X Y : Matrix m n K) (hg : (Xᴴ * Y).PosSemidef) (hk : (Xᴴ * Y).mulVecLin.ker ≤ Y.mulVecLin.ker)
    (T : Matrix m m K) : let L := Y * spectralPseudoInverse (Xᴴ * Y) * Yᴴ
    (T.PosSemidef ∧ T * X = Y) ↔ ∃ N : Matrix m m K, N.PosSemidef ∧ N * X = 0 ∧ T = L + N := by
  intro L
  have h := isLeast_posSemidef_mul_eq X Y hg hk
  have hL : L.PosSemidef ∧ L * X = Y := h.1
  constructor
  · intro ht
    refine ⟨T - L, Matrix.le_iff.mp (h.2 ht), ?_, ?_⟩
    · rw [Matrix.sub_mul, ht.2, hL.2, sub_self]
    · abel
  · rintro ⟨N, hn, hx, rfl⟩
    exact ⟨hL.1.add hn, by rw [Matrix.add_mul, hL.2, hx, add_zero]⟩

-- Two identical input columns e₁, both sent to y = (1,z), have a singular, nonzero cross matrix.
-- The least solution is y y*, including the conjugate in the upper-right entry for nonreal z.
example (z : ℂ) : let X : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; 0, 0]
    let Y : Matrix (Fin 2) (Fin 2) ℂ := !![1, 1; z, z]
    IsLeast {T : Matrix (Fin 2) (Fin 2) ℂ | T.PosSemidef ∧ T * X = Y}
      (vecMulVec ![1, z] (star ![1, z])) := by
  intro X Y
  let G : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun _ _ ↦ 1
  let R : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; z, 0]
  let T := vecMulVec ![1, z] (star ![1, z])
  have hxy : Xᴴ * Y = G := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]
    fin_cases i <;> fin_cases j <;> simp [X, Y, G]
  have hY : Y = R * G := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [R, G, Y]
  have hT : R * G * Rᴴ = T := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply, T, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [R, G]
  have hTX : T * X = Y := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_two, T, vecMulVec_apply]
    fin_cases i <;> fin_cases j <;> simp [X, Y]
  obtain ⟨hg, hk⟩ := (exists_posSemidef_mul_eq_iff X Y).mp
    ⟨T, posSemidef_vecMulVec_self_star _, hTX⟩
  have hleast := isLeast_posSemidef_mul_eq X Y hg hk
  have hG : G.IsHermitian := hxy ▸ hg.isHermitian
  have he : Y * spectralPseudoInverse (Xᴴ * Y) * Yᴴ = T := by
    rw [hxy, hY, conjTranspose_mul, hG.eq]
    calc
      _ = R * (G * spectralPseudoInverse G * G) * Rᴴ := by simp only [Matrix.mul_assoc]
      _ = T := by rw [hG.mul_spectralPseudoInverse_mul, hT]
  rwa [he] at hleast

end MathlibExtTest.LinearAlgebra.Matrix.LeastPSDInterpolant
