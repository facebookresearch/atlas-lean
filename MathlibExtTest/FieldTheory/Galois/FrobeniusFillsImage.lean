/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.FieldTheory.Galois.FrobeniusFillsImage

open MetaMathlibExt.FrobeniusFillsImage

-- The trivial representation has open kernel.
example : IsOpen ((1 : (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ) →* GL (Fin 2) ℚ).ker :
    Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) := by
  rw [MonoidHom.ker_one]
  exact isOpen_univ
