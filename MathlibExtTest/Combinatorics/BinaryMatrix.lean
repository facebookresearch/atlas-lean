/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.BinaryMatrix
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Tests for column supports of binary matrices

The examples compute the column supports of a `3 × 3` binary matrix, among them an empty one (a
zero column) and the full one (a column of ones), and use `Matrix.mem_colSupport`.
-/

@[expose] public section

open Matrix

namespace MathlibExtTest.Combinatorics.BinaryMatrix

/-- A `3 × 3` binary matrix with a zero column `0`, a column `1` of ones and a column `2` with
ones in rows `0` and `2`. -/
def M : Matrix (Fin 3) (Fin 3) Bool :=
  !![false, true, true; false, true, false; false, true, true]

/-- The supports of its three columns: empty, full, and `{0, 2}`. -/
example : M.colSupport 0 = ∅ ∧ M.colSupport 1 = Finset.univ ∧ M.colSupport 2 = {0, 2} := by
  decide

/-- Membership in a support is reading the entry. -/
example : (2 : Fin 3) ∈ M.colSupport 2 ∧ (1 : Fin 3) ∉ M.colSupport 2 :=
  ⟨mem_colSupport.2 rfl, fun h => absurd (mem_colSupport.1 h) (by decide)⟩

/-- The support of a column of a matrix with no rows is empty. -/
example (N : Matrix (Fin 0) (Fin 2) Bool) (j : Fin 2) : N.colSupport j = ∅ :=
  Finset.eq_empty_of_forall_notMem fun i => i.elim0

end MathlibExtTest.Combinatorics.BinaryMatrix
