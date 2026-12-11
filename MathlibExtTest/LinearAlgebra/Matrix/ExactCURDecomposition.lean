/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ExactCURDecomposition
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # An oversampled, rank-deficient overlap and an omitted corner -/

open Matrix

namespace CURTests

private abbrev A (t : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  !![1, 0, 2, 5; 2, 0, 4, 10; 3, 0, 6, t]
private abbrev U : Matrix (Fin 2) (Fin 3) ℝ := !![1, 0, 2; 2, 0, 4]
private noncomputable abbrev V : Matrix (Fin 3) (Fin 2) ℝ :=
  !![1 / 25, 2 / 25; 0, 0; 2 / 25, 4 / 25]

private lemma pinv : U.moorePenrose = V := by
  symm; apply IsMoorePenroseInverse.eq_moorePenrose
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    norm_num [U, V, Matrix.mul_apply, transpose_apply, Fin.sum_univ_two, Fin.sum_univ_three]

-- Selecting the first two rows and first three columns leaves t unseen. Their rectangular
-- overlap has dependent rows, and their CUR product always puts 15 in the missing corner.
example (t : ℝ) : (A t).submatrix Fin.castSucc Fin.castSucc = U ∧
    ((A t).submatrix id Fin.castSucc * U.moorePenrose * (A t).submatrix Fin.castSucc id) = A 15 ∧
    (U.rank = (A t).rank ↔ t = 15) := by
  have overlap : (A t).submatrix Fin.castSucc Fin.castSucc = U := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have cur : (A t).submatrix id Fin.castSucc * U.moorePenrose * (A t).submatrix Fin.castSucc id =
      A 15 := by
    rw [pinv]; ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [A, U, V, Matrix.mul_apply, submatrix_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  refine ⟨overlap, cur, ?_⟩
  have criterion := eq_cur_iff_rank_submatrix_eq (A t) Fin.castSucc Fin.castSucc
  rw [overlap, cur] at criterion; rw [← criterion]; constructor
  · intro h; exact congrArg (fun M : Matrix (Fin 3) (Fin 4) ℝ ↦ M 2 3) h
  · rintro rfl; rfl

end CURTests
