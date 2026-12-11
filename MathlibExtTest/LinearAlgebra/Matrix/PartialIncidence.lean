/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PartialIncidence
import Mathlib.Data.Fintype.BigOperators

/-! # A merged pair of columns and a discarded column -/

private def assignment (j : Fin 3) : Option Unit := if j = 2 then none else some ()

example (a b c : ℕ) :
    ((Matrix.partialIncidence assignment ℕ).mulVec ![a, b, c]) () = a + b := by
  simp [Matrix.mulVec, dotProduct, Matrix.partialIncidence, assignment, Fin.sum_univ_three]

example (i : Unit) : Matrix.partialIncidence assignment ℕ i 2 = 0 := by
  rfl
