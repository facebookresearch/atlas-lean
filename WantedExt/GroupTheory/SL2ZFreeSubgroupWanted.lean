/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

@[expose] public section

namespace MathlibExt.GroupTheory.SL2ZFreeSubgroupWanted

open scoped MatrixGroups

/-- The matrix `[[1, 2], [0, 1]]` in `SL(2, ℤ)`. -/
def a : SL(2, ℤ) :=
  .mk !![1, 2; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- The matrix `[[1, 0], [2, 1]]` in `SL(2, ℤ)`. -/
def b : SL(2, ℤ) :=
  .mk !![1, 0; 2, 1] (by simp [Matrix.det_fin_two_of])

/-- The matrices `a = [[1, 2], [0, 1]]` and `b = [[1, 0], [2, 1]]` freely generate a
free subgroup of rank two in `SL(2, ℤ)`: they are the two elements of a free group basis
of the subgroup they generate.

Source: Clara Löh, *Geometric Group Theory*, Universität Regensburg, summer semester 2022,
version of July 29, 2022, Example 3.4.1,
https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf. -/
public theorem_wanted exists_freeGroupBasis :
    ∃ basis : FreeGroupBasis (Fin 2) (Subgroup.closure ({a, b} : Set SL(2, ℤ))),
      (basis 0 : SL(2, ℤ)) = a ∧ (basis 1 : SL(2, ℤ)) = b

end MathlibExt.GroupTheory.SL2ZFreeSubgroupWanted
