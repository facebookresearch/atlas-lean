/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.Centering

/-! # Boundary and row-mean tests for the centering matrix -/

open Matrix

-- One observation equals its own mean.
private theorem singleton_centering : Matrix.centering (Fin 1) = 0 := by
  ext i j
  have hij : i = j := Subsingleton.elim _ _
  simp [Matrix.centering, hij]

-- A row of two fives has mean five, so both of its centered entries vanish.
private theorem constant_row (j : Fin 2) :
    ((of fun (_ : Unit) (_ : Fin 2) ↦ (5 : ℝ)) * Matrix.centering (Fin 2)) () j = 0 := by
  norm_num [Matrix.mul_centering_apply]
