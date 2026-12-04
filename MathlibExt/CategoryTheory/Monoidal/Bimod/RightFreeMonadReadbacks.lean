/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.RightFree
public import Mathlib.CategoryTheory.Monad.Adjunction

/-!
# The original free-right monad components

The unit is the literal original scalar insertion and the multiplication
is the original free right action. These complete component equations are
derived from the actual free/forget Hom equivalence, including the original
unitor and associator. No monad or computation outcome is supplied.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v
namespace Bimod
open CategoryTheory MonoidalCategory MonObj
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The actual adjunction unit is the original complete free-right generator. -/
theorem rightFreeForgetAdjunction_unit (A B : Mon C) (Y : Mod C A.X) :
    (rightFreeForgetAdjunction A B).unit.app Y = rightFreeGenerator A B Y := by
  apply Mod.hom_ext
  change (rightFreeGenerator A B Y).hom ≫ 𝟙 _ = (rightFreeGenerator A B Y).hom
  exact Category.comp_id _

/-- The actual adjunction counit is the original bimodule right action. -/
theorem rightFreeForgetAdjunction_counit (A B : Mon C) (N : Bimod A B) :
    (rightFreeForgetAdjunction A B).counit.app N = rightFreeCounit N := by
  apply Bimod.hom_ext
  change (rightFreeExtend A B (toLeftModule N) N (𝟙 (toLeftModule N))).hom = N.actRight
  rw [rightFreeExtend_hom, Mod.id_hom', id_whiskerRight]
  change 𝟙 (N.X ⊗ B.X) ≫ N.actRight = N.actRight
  exact Category.id_comp _

/-- The original monad object is precisely the ambient right tensor on the original left module. -/
theorem rightFreeMonad_obj (A B : Mon C) (Y : Mod C A.X) :
    (rightFreeForgetAdjunction A B).toMonad.obj Y =
      Mod.AmbientTensor.rightModule A.X B.X Y := rfl

/-- Every original source module map is retained in the exact original tensor order. -/
theorem rightFreeMonad_map_hom (A B : Mon C) {Y Y' : Mod C A.X} (f : Y ⟶ Y') :
    ((rightFreeForgetAdjunction A B).toMonad.map f).hom = f.hom ▷ B.X := rfl

/-- The complete monad unit inserts the original algebra unit, including its unitor. -/
theorem rightFreeMonad_unit_hom (A B : Mon C) (Y : Mod C A.X) :
    ((rightFreeForgetAdjunction A B).toMonad.η.app Y).hom =
      (ρ_ Y.X).inv ≫ Y.X ◁ η[B.X] := by
  change ((rightFreeForgetAdjunction A B).unit.app Y).hom = _
  rw [rightFreeForgetAdjunction_unit, rightFreeGenerator_hom]
  rfl

/-- The complete monad multiplication is the original free right-module multiplication. -/
theorem rightFreeMonad_mul_hom (A B : Mon C) (Y : Mod C A.X) :
    ((rightFreeForgetAdjunction A B).toMonad.μ.app Y).hom =
      (α_ Y.X B.X B.X).hom ≫ Y.X ◁ μ[B.X] := by
  change ((rightFreeForgetAdjunction A B).counit.app (rightFreeObject A B Y)).hom = _
  rw [rightFreeForgetAdjunction_counit, rightFreeCounit_hom]
  exact rightFreeObject_actRight A B Y

end Bimod
