/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-! # The zero module on the Cartesian unit -/

@[expose] public noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory

namespace CategoryTheory.ModuleObjCat

universe v u

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]

/-- The module on the chosen Cartesian unit. Its group operations and scalar action are the
unique arrows into that unit. -/
def zeroModule (R : RingObjCat C) : ModuleObjCat R.X where
  X := 𝟙_ C
  moduleObj :=
    { toAddGrpObj := inferInstance
      toIsCommAddMonObj := ⟨isTerminalTensorUnit.hom_ext _ _⟩
      toModObj :=
        { smul := toUnit _
          one_smul := isTerminalTensorUnit.hom_ext _ _
          mul_smul := isTerminalTensorUnit.hom_ext _ _ }
      smul_add := isTerminalTensorUnit.hom_ext _ _
      add_smul := isTerminalTensorUnit.hom_ext _ _ }

/-- The module on the Cartesian unit is both initial and terminal, without a zero object in
the ambient category. -/
theorem isZero_zeroModule (R : RingObjCat C) : IsZero (zeroModule R) := by
  apply (IsZero.iff_id_eq_zero _).mpr
  apply ModuleObjCat.hom_ext
  exact isTerminalTensorUnit.hom_ext _ _

end CategoryTheory.ModuleObjCat
