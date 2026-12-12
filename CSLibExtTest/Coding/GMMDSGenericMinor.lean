/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.GMMDSGenericMinor

/-! A two-row pattern for which the only zero-avoiding transversal swaps the columns. -/

open Cslib.CodingTheory.GMMDS

private def diagonalZeros (i : Fin 2) : Finset (Fin 2) := {i}

example (F : Type*) [Field F] :
    let G : Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin 2 × Fin 2) F) :=
      Matrix.of fun i j ↦ if j ∈ diagonalZeros i then 0 else MvPolynomial.X (i, j)
    G.det ≠ 0 := by
  exact det_generic_submatrix_ne_zero F (by decide) le_rfl diagonalZeros
    (by unfold IsAdmissible; decide) (Function.Embedding.refl _)
