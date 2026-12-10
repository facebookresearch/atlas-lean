/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.ModulePreadditive

/-! Preadditive consumers with no scalar commutativity, limits, or closedness assumptions. -/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj MonoidalCategory RingObj ModuleObj

noncomputable section

universe v u

namespace ModulePreadditiveTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] {M N P : ModuleObjCat R}

example : Preadditive (ModuleObjCat R) := inferInstance

example (f g : M ⟶ N) (h : N ⟶ P) : (f - g) ≫ h = f ≫ h - g ≫ h := by
  simp

example (f : M ⟶ N) : (f - f).hom = (0 : M.X ⟶ N.X) := by simp

example (f : M ⟶ N) (n : ℤ) :
    (n • f).hom = n • f.hom := ModuleObjCat.hom_zsmul n f

example (M N : ModuleObjCat R) {A : C} (r : A ⟶ R) :
    (r • (0 : A ⟶ M.X)) ≫ (0 : M ⟶ N).hom = 0 := by
  simp [AddMonObj.comp_zero]

example (f g : M ⟶ N) {A B : C} (q : A ⟶ B) (x : B ⟶ M.X) :
    (f - g).linearMap A (q ≫ x) =
      q ≫ f.linearMap B x - q ≫ g.linearMap B x := by
  simp

example (M N : ModuleObjCat R) (f g : M ⟶ N) :
    ModuleObjCat.homAddHom M N (f - g) = f.hom - g.hom := by
  simp

example (f : M ⟶ N) (n : ℕ) :
    (n • f).hom = n • f.hom := ModuleObjCat.hom_nsmul n f

example (f : M ⟶ N) : (-f).hom = -f.hom := ModuleObjCat.hom_neg f

example (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := ModuleObjCat.hom_add f g

example (M N : ModuleObjCat R) : (0 : M ⟶ N).hom = 0 := ModuleObjCat.hom_zero M N

example (M N : ModuleObjCat R) (A : C) : (0 : M ⟶ N).linearMap A = 0 :=
  ModuleObjCat.Hom.linearMap_zero M N A

example (f g : M ⟶ N) (A : C) :
    (f + g).linearMap A = f.linearMap A + g.linearMap A :=
  ModuleObjCat.Hom.linearMap_add f g A

example (f g : M ⟶ N) : (f - g).hom = f.hom - g.hom := ModuleObjCat.hom_sub f g

example (f g : M ⟶ N) (A : C) :
    (f - g).linearMap A = f.linearMap A - g.linearMap A :=
  ModuleObjCat.Hom.linearMap_sub f g A

end ModulePreadditiveTest
