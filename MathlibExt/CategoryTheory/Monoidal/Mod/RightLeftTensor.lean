/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.MonoidalBar
public import MathlibExt.CategoryTheory.Monoidal.RightModuleFree

/-!
# Monadic modules from the original right action

The standard right-module carrier and every original action map give the
right module over the existing tensor monad, with functorial carrier maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

universe u v

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mod.RightLeftTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {A : C} [MonObj A]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction

/-- The unwrapped original right module action. -/
abbrev rightAction (N : RightModuleFree.Carrier A) : N.X ⊗ A ⟶ N.X := N.mod.smul

theorem rightAction_unit (N : RightModuleFree.Carrier A) :
    (N.X ◁ η[A]) ≫ rightAction N = (ρ_ N.X).hom := by
  exact ModObj.one_smul (M := MonoidalOpposite.mop A) N.X

theorem rightAction_assoc (N : RightModuleFree.Carrier A) :
    (α_ N.X A A).hom ≫ (N.X ◁ μ[A]) ≫ rightAction N =
      (rightAction N ▷ A) ≫ rightAction N := by
  have h := ModObj.mul_smul (M := MonoidalOpposite.mop A) N.X
  change (N.X ◁ μ[A]) ≫ rightAction N =
    (α_ N.X A A).inv ≫ (rightAction N ▷ A) ≫ rightAction N at h
  rw [h, Iso.hom_inv_id_assoc]

theorem rightAction_map {N N' : RightModuleFree.Carrier A} (f : N ⟶ N') :
    (f.hom ▷ A) ≫ rightAction N' = rightAction N ≫ f.hom := by
  exact (IsModHom.smul_hom (A := MonoidalOpposite.mop A) (f := f.hom)).symm

/-- The existing tensor monad module of an actual standard right module. -/
def rightMonad (N : RightModuleFree.Carrier A) : Monad.RightModule (Monad.tensorMonad A) C :=
  Monad.rightModuleOfRightAction N.X A (rightAction N)
    (rightAction_unit N) (rightAction_assoc N)

/-- This is the original underlying tensor functor, with its original action. -/
theorem rightMonad_functor (N : RightModuleFree.Carrier A) :
    (rightMonad N).functor = tensorLeft N.X := rfl

theorem rightMonad_action (N : RightModuleFree.Carrier A) (X : C) :
    (rightMonad N).action.app X =
      (α_ N.X A X).inv ≫ (rightAction N ▷ X) := rfl

/-- Actual right module morphisms induce the already defined compatible monadic maps. -/
def rightMonadMap {N N' : RightModuleFree.Carrier A} (f : N ⟶ N') :
    rightMonad N ⟶ rightMonad N' :=
  Monad.rightModuleHomOfRightComp f.hom (rightAction_map f)

theorem rightMonadMap_app {N N' : RightModuleFree.Carrier A}
    (f : N ⟶ N') (X : C) : (rightMonadMap f).f.app X = f.hom ▷ X := rfl

@[simp] theorem rightMonadMap_id (N : RightModuleFree.Carrier A) :
    rightMonadMap (𝟙 N) = 𝟙 (rightMonad N) := by
  ext X
  change (𝟙 N.X) ▷ X = 𝟙 (N.X ⊗ X)
  exact id_whiskerRight N.X X

theorem rightMonadMap_comp {N N' N'' : RightModuleFree.Carrier A}
    (f : N ⟶ N') (g : N' ⟶ N'') :
    rightMonadMap (f ≫ g) = rightMonadMap f ≫ rightMonadMap g := by
  ext X
  change (f.hom ≫ g.hom) ▷ X = (f.hom ▷ X) ≫ (g.hom ▷ X)
  exact comp_whiskerRight f.hom g.hom X

/-- The original carrier/action conversion is functorial on all right modules. -/
def rightMonadic : RightModuleFree.Carrier A ⥤ Monad.RightModule (Monad.tensorMonad A) C where
  obj := rightMonad
  map := rightMonadMap
  map_id := rightMonadMap_id
  map_comp := rightMonadMap_comp


end CategoryTheory.Mod.RightLeftTensor
