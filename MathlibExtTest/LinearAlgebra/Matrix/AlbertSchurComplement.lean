/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import MathlibExt.LinearAlgebra.Matrix.AlbertSchurComplement

@[expose] public section

open _root_.Matrix MathlibExt.LinearAlgebra.Matrix.AlbertSchurComplement

namespace MathlibExtTest.LinearAlgebra.Matrix.AlbertSchurComplement

/-- The singular positive semidefinite matrix `diag (1, 0)`. -/
private abbrev C₀ : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

/-- The row vector `(1 0)`. -/
private abbrev B₀ : Matrix (Fin 1) (Fin 2) ℝ := !![1, 0]

private theorem C₀_posSemidef : C₀.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [C₀]
  · simp [C₀, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (v 0)]

/-- `diag (1, 0)` is its own Moore–Penrose inverse. -/
private theorem isMoorePenroseInverse_C₀ : Matrix.IsMoorePenroseInverse C₀ C₀ := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [C₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

/-- With the singular block `C = diag (1, 0)` and `B = (1 0)`, whose transpose lies in the range
of `C`, the generalized Schur complement of `[[1, B], [Bᵀ, C]]` is `1 - 1 = 0`, so the `3 × 3`
block matrix is positive semidefinite although `C` is not invertible. -/
example :
    (Matrix.fromBlocks (!![1] : Matrix (Fin 1) (Fin 1) ℝ) B₀ B₀ᵀ C₀).PosSemidef := by
  rw [posSemidef_fromBlocks_iff_of_isMoorePenroseInverse _ _ isMoorePenroseInverse_C₀]
  refine ⟨C₀_posSemidef, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [C₀, B₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]
  · have : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) - B₀ * C₀ * B₀ᵀ = 0 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [C₀, B₀, Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact Matrix.PosSemidef.zero

/-- The range form of the range condition: every `Bᵀ u` lies in the range of `C = diag (1, 0)`. -/
example (u : Fin 1 → ℝ) : B₀ᵀ *ᵥ u ∈ LinearMap.range C₀.mulVecLin := by
  have h := (sub_mul_moorePenrose_mul_eq_zero_iff B₀ C₀).mp
  rw [← isMoorePenroseInverse_C₀.eq_moorePenrose] at h
  refine h ?_ u
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [C₀, B₀, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail]

/-- Lowering the corner entry from `1` to `1/2` makes the generalized Schur complement negative,
so the block matrix is no longer positive semidefinite, even though the range condition holds. -/
example :
    ¬ (Matrix.fromBlocks (!![1 / 2] : Matrix (Fin 1) (Fin 1) ℝ) B₀ B₀ᵀ C₀).PosSemidef := by
  rw [posSemidef_fromBlocks_iff_of_isMoorePenroseInverse _ _ isMoorePenroseInverse_C₀]
  rintro ⟨-, -, h⟩
  have := h.diag_nonneg (i := 0)
  simp [C₀, B₀, Matrix.vecHead, Matrix.vecTail] at this
  norm_num at this

/-- The row vector `(0 1)`, whose transpose is not in the range of `diag (1, 0)`. -/
private abbrev B₁ : Matrix (Fin 1) (Fin 2) ℝ := !![0, 1]

/-- With the same singular block `C = diag (1, 0)` and `B = (0 1)`, `C` is positive semidefinite and
the generalized Schur complement `1 - B C⁺ Bᵀ = 1` is positive semidefinite, but the range
condition fails, so the block matrix is not positive semidefinite: the range condition is not
implied by the other two. -/
example :
    C₀.PosSemidef ∧ ((!![1] : Matrix (Fin 1) (Fin 1) ℝ) - B₁ * C₀ * B₁ᵀ).PosSemidef ∧
      ¬ (Matrix.fromBlocks (!![1] : Matrix (Fin 1) (Fin 1) ℝ) B₁ B₁ᵀ C₀).PosSemidef := by
  refine ⟨C₀_posSemidef, ?_, ?_⟩
  · have : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) - B₁ * C₀ * B₁ᵀ = 1 := by
      ext i j
      fin_cases i
      fin_cases j
      simp [C₀, B₁, Matrix.vecHead, Matrix.vecTail]
    rw [this]
    exact Matrix.PosSemidef.one
  · rw [posSemidef_fromBlocks_iff_of_isMoorePenroseInverse _ _ isMoorePenroseInverse_C₀]
    rintro ⟨-, h, -⟩
    have := congrFun (congrFun h 1) 0
    simp [C₀, B₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.vecHead, Matrix.vecTail] at this

/-- With `C = 0` the Moore–Penrose inverse is `0` and the range condition fails for any `B ≠ 0`,
so no choice of the corner block makes `[[A, 1], [1, 0]]` positive semidefinite. -/
example (a : ℝ) :
    ¬ (Matrix.fromBlocks (!![a] : Matrix (Fin 1) (Fin 1) ℝ) (!![1] : Matrix (Fin 1) (Fin 1) ℝ)
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (0 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  rw [posSemidef_fromBlocks_iff]
  rintro ⟨-, h, -⟩
  have := congrFun (congrFun h 0) 0
  simp at this

/-- For an invertible block `C = 1` the criterion is the usual Schur complement criterion; here
`[[1, 1], [1, 1]]` is positive semidefinite because `1 - 1 * 1 * 1 = 0`. -/
example :
    (Matrix.fromBlocks (!![1] : Matrix (Fin 1) (Fin 1) ℝ) (!![1] : Matrix (Fin 1) (Fin 1) ℝ)
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ (1 : Matrix (Fin 1) (Fin 1) ℝ)).PosSemidef := by
  rw [posSemidef_fromBlocks_iff, Matrix.moorePenrose_eq_inv_of_isUnit isUnit_one]
  refine ⟨Matrix.PosSemidef.one, by simp, ?_⟩
  have : (!![1] : Matrix (Fin 1) (Fin 1) ℝ) - !![1] * (1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *
      (!![1] : Matrix (Fin 1) (Fin 1) ℝ)ᵀ = 0 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.vecHead, Function.swap]
  rw [this]
  exact Matrix.PosSemidef.zero

end MathlibExtTest.LinearAlgebra.Matrix.AlbertSchurComplement
