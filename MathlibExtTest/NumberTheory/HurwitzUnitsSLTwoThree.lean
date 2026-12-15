/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.HurwitzUnitsSLTwoThree

open MathlibExt.NumberTheory

#print axioms hurwitzUnitsModThreeEquiv

example : Nonempty (Quaternion.hurwitzOrderˣ ≃* Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  ⟨hurwitzUnitsModThreeEquiv⟩

example (u : Quaternion.hurwitzOrderˣ) (h : u.val.val = (⟨0,1,0,0⟩ : Quaternion ℚ)) :
    (hurwitzUnitsModThreeEquiv u).val = !![0,-1;1,0] := by
  apply (hurwitzUnitsModThreeEquiv_apply u 0 1 0 0 (by simpa using h)).trans
  decide +kernel

#print axioms hurwitzUnitsModThreeEquiv_apply
