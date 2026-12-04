/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.OuterTensor
public import MathlibExt.CategoryTheory.Monoidal.Bimod.Opposite
public import MathlibExt.CategoryTheory.Monoidal.Bimod.RightFreeMonadReadbacks
public import MathlibExt.CategoryTheory.Monoidal.Mod.RightLeftTensor
public import MathlibExt.CategoryTheory.Monad.AdjunctionLeftModule

/-!
# Original monadic modules for the bare bimodule bar

The induced free-right monad tensors the original first left module with
the middle algebra. The original last bimodule's left action contracts
that middle factor, preserving both outer actions. The existing opposite
monoidal bar module proves its unit and multiplication laws; the complete
original free-right component equations identify those same maps.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v

namespace Bimod.BareBarModules
open CategoryTheory MonoidalCategory MonoidalOpposite MonObj
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A B D : Mon C)

/-- The actual original right-free adjunction supplies the monad on left A modules. -/
abbrev monad := (rightFreeForgetAdjunction A B).toMonad

/-- The bare tensor functor retains the original outer left and right actions. -/
def targetFunctor (M : Bimod B D) : Mod C A.X ⥤ Bimod A D :=
  OuterTensor.rightFunctor A D (toRightModule M)

/-- The whole original source module map is right-whiskered by the original last factor. -/
theorem targetFunctor_map_hom (M : Bimod B D) {Y Y' : Mod C A.X} (f : Y ⟶ Y') :
    ((targetFunctor A B D M).map f).hom = f.hom ▷ M.X :=
  OuterTensor.rightFunctor_map_hom A D (toRightModule M) f

/-- Contract the middle algebra by the original last factor's left action. -/
def action (M : Bimod B D) :
    (monad A B).toFunctor ⋙ targetFunctor A B D M ⟶ targetFunctor A B D M where
  app Y := OuterTensor.contract A B D Y M
  naturality Y Y' f := by
    apply Bimod.hom_ext
    change ((f.hom ▷ B.X) ⊗ₘ (𝟙 M.X)) ≫
        ((α_ Y'.X B.X M.X).hom ≫ (𝟙 Y'.X ⊗ₘ M.actLeft)) =
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft)) ≫
        (f.hom ⊗ₘ (𝟙 M.X))
    simp only [tensorHom_id, id_tensorHom]
    rw [associator_naturality_left_assoc, ← whisker_exchange, Category.assoc]

/-- Every action component is the literal original associator and left action. -/
theorem action_hom (M : Bimod B D) (Y : Mod C A.X) :
    ((action A B D M).app Y).hom =
      (α_ Y.X B.X M.X).hom ≫ Y.X ◁ M.actLeft :=
  OuterTensor.contract_hom A B D Y M

/-- The existing original monoidal bar module in the opposite category supplies the scalar laws. -/
abbrev oppositeRightModule (M : Bimod B D) :=
  Mod.RightLeftTensor.rightMonad (toRightModule (mopBimodule M))

/-- The full structured unit law is derived from those original scalar maps. -/
theorem action_unit (M : Bimod B D) (Y : Mod C A.X) :
    (targetFunctor A B D M).map ((monad A B).η.app Y) ≫ (action A B D M).app Y =
      𝟙 ((targetFunctor A B D M).obj Y) := by
  have h := congrArg Quiver.Hom.unmop
    (Monad.RightModule.unit_app (oppositeRightModule B D M) (mop Y.X))
  change (((ρ_ Y.X).inv ≫ Y.X ◁ η[B.X]) ▷ M.X) ≫
      (α_ Y.X B.X M.X).hom ≫ Y.X ◁ M.actLeft = 𝟙 (Y.X ⊗ M.X) at h
  apply Bimod.hom_ext
  change (((monad A B).η.app Y).hom ⊗ₘ (𝟙 M.X)) ≫
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft)) = 𝟙 (Y.X ⊗ M.X)
  rw [rightFreeMonad_unit_hom]
  change ((((ρ_ Y.X).inv ≫ Y.X ◁ η[B.X]) ⊗ₘ (𝟙 M.X)) ≫
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft))) = 𝟙 (Y.X ⊗ M.X)
  simp only [tensorHom_id, id_tensorHom]
  exact h

/-- The full structured multiplication law retains every original algebra multiplication. -/
theorem action_assoc (M : Bimod B D) (Y : Mod C A.X) :
    (targetFunctor A B D M).map ((monad A B).μ.app Y) ≫ (action A B D M).app Y =
      (action A B D M).app ((monad A B).obj Y) ≫ (action A B D M).app Y := by
  have h := congrArg Quiver.Hom.unmop
    (Monad.RightModule.assoc_app (oppositeRightModule B D M) (mop Y.X))
  change (((α_ Y.X B.X B.X).hom ≫ Y.X ◁ μ[B.X]) ▷ M.X) ≫
      ((α_ Y.X B.X M.X).hom ≫ Y.X ◁ M.actLeft) =
    ((α_ (Y.X ⊗ B.X) B.X M.X).hom ≫ (Y.X ⊗ B.X) ◁ M.actLeft) ≫
      ((α_ Y.X B.X M.X).hom ≫ Y.X ◁ M.actLeft) at h
  apply Bimod.hom_ext
  change (((monad A B).μ.app Y).hom ⊗ₘ (𝟙 M.X)) ≫
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft)) =
    ((α_ (Y.X ⊗ B.X) B.X M.X).hom ≫ (𝟙 (Y.X ⊗ B.X) ⊗ₘ M.actLeft)) ≫
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft))
  rw [rightFreeMonad_mul_hom]
  change ((((α_ Y.X B.X B.X).hom ≫ Y.X ◁ μ[B.X]) ⊗ₘ (𝟙 M.X)) ≫
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft))) =
    ((α_ (Y.X ⊗ B.X) B.X M.X).hom ≫ (𝟙 (Y.X ⊗ B.X) ⊗ₘ M.actLeft)) ≫
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft))
  simp only [tensorHom_id, id_tensorHom]
  exact h

/-- All original outer actions and scalar laws construct the actual right monadic module. -/
def rightModule (M : Bimod B D) : Monad.RightModule (monad A B) (Bimod A D) :=
  Monad.RightModule.mk (targetFunctor A B D M) (action A B D M)
    (action_unit A B D M) (action_assoc A B D M)

/-- The original first bimodule provides the canonical left monadic module by its right action. -/
def leftModule : Monad.LeftModule (Bimod A B) (monad A B) :=
  Monad.adjLeftModule (rightFreeForgetAdjunction A B)

/-- Every original last-factor morphism is retained as a natural outer-action map. -/
def targetMap {M M' : Bimod B D} (g : M ⟶ M') :
    targetFunctor A B D M ⟶ targetFunctor A B D M' where
  app Y := OuterTensor.map A D (𝟙 Y) ((rightModuleFunctor B D).map g)
  naturality Y Y' f := by
    apply Bimod.hom_ext
    change (f.hom ⊗ₘ (𝟙 M.X)) ≫ (𝟙 Y'.X ⊗ₘ g.hom) =
      (𝟙 Y.X ⊗ₘ g.hom) ≫ (f.hom ⊗ₘ (𝟙 M'.X))
    simp only [tensorHom_id, id_tensorHom]
    exact (whisker_exchange f.hom g.hom).symm

/-- The full coefficient map is the original left whiskering by the bare first factor. -/
theorem targetMap_hom {M M' : Bimod B D} (g : M ⟶ M') (Y : Mod C A.X) :
    ((targetMap A B D g).app Y).hom = Y.X ◁ g.hom := by
  change (𝟙 Y.X) ⊗ₘ g.hom = _
  simp only [id_tensorHom]

/-- The original last-factor map commutes with its actual middle-algebra action. -/
def rightModuleMap {M M' : Bimod B D} (g : M ⟶ M') :
    rightModule A B D M ⟶ rightModule A B D M' where
  f := targetMap A B D g
  h := by
    apply NatTrans.ext
    funext Y
    change (targetMap A B D g).app ((monad A B).obj Y) ≫ (action A B D M').app Y =
      (action A B D M).app Y ≫ (targetMap A B D g).app Y
    apply Bimod.hom_ext
    change (𝟙 (Y.X ⊗ B.X) ⊗ₘ g.hom) ≫
        ((α_ Y.X B.X M'.X).hom ≫ (𝟙 Y.X ⊗ₘ M'.actLeft)) =
      ((α_ Y.X B.X M.X).hom ≫ (𝟙 Y.X ⊗ₘ M.actLeft)) ≫ (𝟙 Y.X ⊗ₘ g.hom)
    simp only [id_tensorHom]
    rw [associator_naturality_right_assoc, ← whiskerLeft_comp,
      ← g.left_act_hom, whiskerLeft_comp, Category.assoc]

/-- Both original bimodule actions and all maps vary in the same actual right-module functor. -/
def rightModuleFunctor : Bimod B D ⥤ Monad.RightModule (monad A B) (Bimod A D) where
  obj := rightModule A B D
  map := rightModuleMap A B D
  map_id M := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext Y
    apply Bimod.hom_ext
    change (𝟙 Y.X ⊗ₘ 𝟙 M.X) = 𝟙 (Y.X ⊗ M.X)
    simp only [id_tensorHom, whiskerLeft_id]
  map_comp g h := by
    apply Monad.Algebra.Hom.ext
    apply NatTrans.ext
    funext Y
    apply Bimod.hom_ext
    change (𝟙 Y.X ⊗ₘ (g.hom ≫ h.hom)) =
      (𝟙 Y.X ⊗ₘ g.hom) ≫ (𝟙 Y.X ⊗ₘ h.hom)
    simp only [id_tensorHom, whiskerLeft_comp]

end Bimod.BareBarModules
