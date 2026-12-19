/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModuleZero
import all MathlibExtTest.CategoryTheory.Monoidal.Closed.PointwiseRing

/-! The zero internal module in `Type` has carrier `PUnit`, not the empty type. -/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace ModuleZeroTests

attribute [local instance] PointwiseRingTest.typeRingObj

private abbrev R : RingObjCat (Type 0) := RingObjCat.mk ℤ
private abbrev M : ModuleObjCat R.X := ModuleObjCat.regular R.X
private abbrev Z : ModuleObjCat R.X := ModuleObjCat.zeroModule R

example : Z.X = PUnit := rfl
example : (AddMonObj.zero (X := Z.X)) PUnit.unit = PUnit.unit := rfl
example : (AddMonObj.add (X := Z.X)) (PUnit.unit, PUnit.unit) = PUnit.unit := rfl
example : (AddGrpObj.neg (X := Z.X)) PUnit.unit = PUnit.unit := rfl
example : (ModObj.smul (M := R.X) (X := Z.X)) (3, PUnit.unit) = PUnit.unit := rfl

example : (AddMonObj.add (X := M.X)) ((2 : ℤ), (3 : ℤ)) = (5 : ℤ) := rfl
example : (ModObj.smul (M := R.X) (X := M.X)) (3, (2 : ℤ)) = (6 : ℤ) := rfl

-- The native zero maps have the terminal arrow and the original zero section as carriers.
example : ((0 : M ⟶ Z).hom) (6 : ℤ) = PUnit.unit := rfl
example : ((0 : Z ⟶ M).hom) PUnit.unit = (0 : ℤ) := rfl
example : (((0 : M ⟶ Z) ≫ (0 : Z ⟶ M)).hom) (6 : ℤ) = (0 : ℤ) := rfl

example (f : M ⟶ Z) : f = 0 := (ModuleObjCat.isZero_zeroModule R).eq_of_tgt f 0
example (f : Z ⟶ M) : f = 0 := (ModuleObjCat.isZero_zeroModule R).eq_of_src f 0

end ModuleZeroTests
