/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Monoidal.Bimod
import all Mathlib.CategoryTheory.Monoidal.Bimod
public import MathlibExt.CategoryTheory.Monoidal.RightModuleFree

/-!
# The original one-sided modules of a bimodule

Forgetting either action retains the literal carrier and the other original
action. Every original bimodule map is retained in both one-sided forgetful functors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory MonoidalCategory MonoidalOpposite MonObj
open scoped MonoidalCategory

namespace Bimod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A B : Mon C}

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The original left module, with no change of carrier or left action. -/
def toLeftModule (M : Bimod A B) : Mod C A.X where
  X := M.X
  mod :=
    { smul := M.actLeft
      one_smul := M.one_actLeft
      mul_smul := M.left_assoc }

/-- The original right module, with no change of carrier or right action. -/
def toRightModule (M : Bimod A B) : RightModuleFree.Carrier B.X where
  X := M.X
  mod :=
    { smul := M.actRight
      one_smul := M.actRight_one
      mul_smul := M.right_assoc }

/-- Forgetting the right action retains every original left-module map. -/
def leftModuleFunctor (A B : Mon C) : Bimod A B ⥤ Mod C A.X where
  obj := toLeftModule
  map f := Mod.Hom.mk' f.hom f.left_act_hom
  map_id _ := by apply Mod.hom_ext; rfl
  map_comp _ _ := by apply Mod.hom_ext; rfl

/-- Forgetting the left action retains every original right-module map. -/
def rightModuleFunctor (A B : Mon C) : Bimod A B ⥤ RightModuleFree.Carrier B.X where
  obj := toRightModule
  map f := Mod.Hom.mk' f.hom f.right_act_hom
  map_id _ := by apply Mod.hom_ext; rfl
  map_comp _ _ := by apply Mod.hom_ext; rfl

/-- The complete left one-sided forgetful functor is the original bimodule forgetful functor. -/
theorem leftModuleFunctor_forget (A B : Mon C) :
    leftModuleFunctor A B ⋙ Mod.forget A.X = forget (B := B) A := rfl

/-- The complete right one-sided forgetful functor is the original
bimodule forgetful functor. -/
theorem rightModuleFunctor_forget (A B : Mon C) :
    rightModuleFunctor A B ⋙ Mod.forget (D := C) (mop B.X) =
      forget (B := B) A := rfl

end Bimod
