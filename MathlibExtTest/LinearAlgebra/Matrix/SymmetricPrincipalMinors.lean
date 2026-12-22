/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.SymmetricPrincipalMinors
import Mathlib.LinearAlgebra.Matrix.Notation

open Matrix

namespace MathlibExtTest.LinearAlgebra.Matrix.SymmetricPrincipalMinors

private abbrev reducible (a : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![1, a, 0; a, 1, 0; 0, 0, 3]

-- The last vertex is isolated. Flipping one endpoint of the edge preserves all principal minors.
example : ∀ k (e : Fin k ↪ Fin 3), ((reducible 2).submatrix e e).det =
    ((reducible (-2)).submatrix e e).det := by
  have sym (a : ℝ) : (reducible a).IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  apply (isSymm_principalMinors_eq_iff_diagonal_sign _ _ (sym _) (sym _)).mpr
  refine ⟨![-1, 1, 1], ?_, ?_⟩
  · intro i; fin_cases i <;> simp
  · ext i j; fin_cases i <;> fin_cases j <;> norm_num [reducible, diagonal_mul, mul_diagonal]

private abbrev cycle (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, a; 1, 0, 1, 0; 0, 1, 0, 1; a, 0, 1, 0]

-- One- and two-vertex minors see the diagonal entries and the squared edge weights, not the sign
-- of the product around a chordless cycle.
example : (∀ i, cycle 1 i i = cycle (-1) i i) ∧
    ∀ e : Fin 2 ↪ Fin 4, ((cycle 1).submatrix e e).det = ((cycle (-1)).submatrix e e).det := by
  constructor
  · intro i; fin_cases i <;> rfl
  · intro e
    simp only [det_fin_two, submatrix_apply]
    generalize e 0 = i
    generalize e 1 = j
    fin_cases i <;> fin_cases j <;> norm_num [cycle]

-- Flipping a single edge of the chordless four-cycle changes its full determinant, although
-- every three-vertex deletion gives a path with zero determinant.
example : (∀ i : Fin 4, ((cycle 1).submatrix i.succAbove i.succAbove).det =
      ((cycle (-1)).submatrix i.succAbove i.succAbove).det) ∧
    ¬ ∃ d : Fin 4 → ℝ, (∀ i, d i = 1 ∨ d i = -1) ∧
      cycle (-1) = diagonal d * cycle 1 * diagonal d := by
  constructor
  · intro i; fin_cases i <;> norm_num [det_fin_three, submatrix_apply, cycle, Fin.succAbove]
  · intro h
    have sym (a : ℝ) : (cycle a).IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> rfl
    have e := (isSymm_principalMinors_eq_iff_diagonal_sign _ _ (sym _) (sym _)).mpr h 4
      (Function.Embedding.refl _)
    change (cycle 1).det = (cycle (-1)).det at e
    norm_num [det_succ_row_zero, Fin.sum_univ_succ, det_fin_three, submatrix_apply, Fin.succAbove,
      cycle] at e

end MathlibExtTest.LinearAlgebra.Matrix.SymmetricPrincipalMinors
