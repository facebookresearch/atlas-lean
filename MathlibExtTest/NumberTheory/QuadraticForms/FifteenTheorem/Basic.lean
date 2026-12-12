/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Compute
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Gram

/-!
# Tests for the basic operations of the fifteen theorem proof

Transport along an integer matrix, scaling by squares, orthogonal sums with a one-dimensional
form, the agreement of `qf` with Mathlib's `Matrix.toQuadraticForm'` and with the statement's
`evalQ`, and the computable versions of the form and of the determinant.
-/

@[expose] public section

namespace FifteenTheoremBasicTest

open MathlibExt.NumberTheory.FifteenTheorem

/-- The form `x² + y² + 3 z²`. -/
abbrev G113 : Matrix (Fin 3) (Fin 3) ℤ := ofList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 3]]

theorem G113_reps_seven : Reps G113 7 :=
  reps_diag3 2 0 1 (by norm_num)

/-- Scaling by `2 ^ 2`. -/
example : Reps G113 28 := by
  have h := G113_reps_seven.sq_mul 2
  norm_num at h
  exact h

/-- An orthogonal sum with `⟨5⟩`: `7 + 5 * 2 ^ 2 = 27`. -/
example : Reps (blockDiag1 G113 5) 27 := by
  have h := G113_reps_seven.blockDiag1 5 2
  norm_num at h
  exact h

/-- Transport along the swap of the first two coordinates. -/
example {m : ℤ} (h : Reps ((Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]).transpose * G113 *
    Matrix.of ![![0, 1, 0], ![1, 0, 0], ![0, 0, 1]]) m) : Reps G113 m :=
  h.of_transpose_mul_mul

/-- `qf` is Mathlib's `Matrix.toQuadraticForm'`. -/
example (x : Fin 3 → ℤ) : qf G113 x = G113.toQuadraticForm' x :=
  qf_eq_toQuadraticForm' G113 x

/-- The form at an explicit vector. -/
example : qf G113 ![1, 2, 3] = 32 := by
  rw [qf_diag3_vec]
  norm_num

/-- The exceptional sets: `7` is of the form `4 ^ a (8 b + 7)`, `6` is not. -/
example : InExc 2 4 [7, 15] 7 := ⟨0, 7, by norm_num, by decide, by decide⟩

example : ¬ InExc 2 4 [7, 15] 6 :=
  not_inExc_of_mod (by decide) (by decide)

/-- The computable form agrees with `qf`. -/
example : qfList 3 [[1, 0, 0], [0, 1, 0], [0, 0, 3]] [1, 2, 3] = 32 := by decide

example : qf G113 (fun i => [1, 2, 3].getD i 0) = 32 := by
  rw [qf_ofList_getD]
  decide

/-- The computable determinant agrees with `Matrix.det`. -/
example : (ofList 3 [[2, 1, 0], [1, 2, 0], [0, 0, 1]]).det = 3 := by
  rw [ofList_eq_finMat, ← detR_eq_det]
  decide

/-- Cauchy–Schwarz for the entries of a Gram matrix. -/
example {n k : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hQ : Q.PosDef) (v : Fin k → Fin n → ℤ)
    (i j : Fin k) : gram Q v i j ^ 2 ≤ gram Q v i i * gram Q v j j :=
  gram_sq_le hQ v i j

end FifteenTheoremBasicTest
