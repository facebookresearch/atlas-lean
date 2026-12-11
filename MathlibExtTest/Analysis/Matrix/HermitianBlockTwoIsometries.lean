/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.Matrix.HermitianBlockTwoIsometries
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.LinearAlgebra.Matrix.Rank

open Matrix
open scoped ComplexOrder

namespace HermitianBlockTwoIsometriesTest

private abbrev Small := Fin 2
private noncomputable def column : Matrix Small (Fin 1) ℂ := of fun i _ ↦ ![1, Complex.I] i
private noncomputable def P : Matrix Small Small ℂ := column * columnᴴ

-- All four blocks are P. The partial trace 2P is singular but nonzero, and P has a
-- nonreal off-diagonal entry. Positivity is checked by factoring the whole matrix.
example : (P + P).det = 0 ∧ (P + P) 1 0 = 2 * Complex.I ∧
    ∃ U V : Matrix (Small ⊕ Small) Small ℂ, Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧
      fromBlocks P P P P = (1 / 2 : ℂ) • (U * (P + P) * Uᴴ + V * (P + P) * Vᴴ) := by
  have hP : P.IsHermitian := (posSemidef_self_mul_conjTranspose column).isHermitian
  have h : (fromBlocks P P P P).PosSemidef := by
    have h' := posSemidef_self_mul_conjTranspose (fromRows column column)
    rwa [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul_fromCols] at h'
  refine ⟨?_, ?_, ?_⟩
  · norm_num [P, column, det_fin_two, Matrix.mul_apply, Fin.sum_univ_one, conjTranspose_apply,
      Complex.ext_iff]
  · simp [P, column, Matrix.mul_apply, two_mul]
  · have h' : (fromBlocks P P Pᴴ P).PosSemidef := by rwa [hP.eq]
    simpa only [hP.eq] using h'.exists_two_isometries_of_hermitian_blocks hP

-- In contrast, the 2-by-2 identity cannot equal one congruence of its 1-by-1 partial
-- trace. This rank obstruction shows that the two terms cannot always be the same.
example : ¬ ∃ U : Matrix (Fin 1 ⊕ Fin 1) (Fin 1) ℂ,
    (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ) =
      U * (1 + 1 : Matrix (Fin 1) (Fin 1) ℂ) * Uᴴ := by
  rintro ⟨U, h⟩
  have hle := (rank_mul_le_left (U * (1 + 1 : Matrix (Fin 1) (Fin 1) ℂ)) Uᴴ).trans
    (rank_le_card_width _)
  rw [← h, rank_one] at hle
  simp at hle

end HermitianBlockTwoIsometriesTest
