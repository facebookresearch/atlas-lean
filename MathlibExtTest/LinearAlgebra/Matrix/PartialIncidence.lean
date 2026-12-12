/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.LinearAlgebra.Matrix.PartialIncidence
import Mathlib.Algebra.BigOperators.Fin

/-! # A merged pair of columns and a discarded column -/

private def assignment (j : Fin 3) : Option Unit := if j = 2 then none else some ()

example (w : Fin 3 → ℕ) : ((Matrix.partialIncidence assignment ℕ).mulVec w) () = w 0 + w 1 := by
  simp [Matrix.mulVec, dotProduct, Matrix.partialIncidence, assignment, Fin.sum_univ_succ]

example (i : Unit) : Matrix.partialIncidence assignment ℕ i 2 = 0 := by
  rfl
