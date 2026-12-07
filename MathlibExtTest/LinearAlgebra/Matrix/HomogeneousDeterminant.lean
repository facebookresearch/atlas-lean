/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.LinearAlgebra.Matrix.HomogeneousDeterminant

open scoped BigOperators
open MvPolynomial

private noncomputable def mixedRows : Matrix (Fin 2) (Fin 2) (MvPolynomial Unit ℤ) :=
  !![X (), 0; 0, X () ^ 2]

example : mixedRows.det.IsHomogeneous 3 := by
  have h := Matrix.isHomogeneous_det_of_row mixedRows (fun i ↦ i.val + 1) (by
    intro i j
    fin_cases i <;> fin_cases j
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
    · change (X () ^ 2 : MvPolynomial Unit ℤ).IsHomogeneous 2
      simpa using (isHomogeneous_X (R := ℤ) ()).pow 2)
  simpa [Fin.sum_univ_two] using h

example : mixedRows.det = X () ^ 3 := by
  rw [mixedRows, Matrix.det_fin_two_of]
  ring
