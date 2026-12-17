/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Matrix.SpecialLinearGroup.FinThreeBoundedGeneration

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Tests for bounded generation of `SL₃` over a field

The cyclic permutation matrix of `SL₃(ZMod 3)` as a product of at most `17` transvections.
-/

open Matrix Matrix.SpecialLinearGroup

namespace MathlibExtTest.LinearAlgebra.Matrix.SpecialLinearGroup.FinThreeBoundedGeneration

/-- The cyclic permutation matrix, of determinant one, in `SL₃(ZMod 3)`. -/
def cyclic : SpecialLinearGroup (Fin 3) (ZMod 3) :=
  ⟨!![0, 1, 0; 0, 0, 1; 1, 0, 0], by simp [det_fin_three]⟩

/-- The cyclic permutation matrix is a product of at most `17` transvections. -/
example : ∃ L : List (TransvectionStruct (Fin 3) (ZMod 3)), L.length ≤ 17 ∧
    cyclic = (L.map TransvectionStruct.toSpecialLinearGroup).prod :=
  exists_list_transvectionStruct_prod_eq_fin_three cyclic

end MathlibExtTest.LinearAlgebra.Matrix.SpecialLinearGroup.FinThreeBoundedGeneration

end
