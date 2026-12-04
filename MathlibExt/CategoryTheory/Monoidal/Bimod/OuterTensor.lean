/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Bimod.RightFree
public import Mathlib.CategoryTheory.Functor.Currying

/-!
# Original outer actions on the whole ambient tensor

The left action is retained on the original first factor, and the right
action is retained on the original last factor. The actual module wrapping
and ambient tensor functors prove both module laws. Their middle commuting
law follows from the original associator and whisker exchange. No braiding,
regular-bimodule cofibrancy or model outcome is required.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false
universe u v

namespace Bimod.OuterTensor
open CategoryTheory MonoidalCategory MonoidalOpposite MonObj
attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The independent original left and right tensor actions commute. -/
theorem action_commute (P Q R S : C) (a : P ⊗ Q ⟶ Q) (b : R ⊗ S ⟶ R) :
    ((α_ P Q R).inv ≫ a ▷ R) ▷ S ≫ (α_ Q R S).hom ≫ Q ◁ b =
      (α_ P (Q ⊗ R) S).hom ≫ P ◁ ((α_ Q R S).hom ≫ Q ◁ b) ≫
        (α_ P Q R).inv ≫ a ▷ R := by
  simp only [comp_whiskerRight, whiskerLeft_comp, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange]
  rw [associator_inv_naturality_right_assoc]
  have h : ((α_ P Q R).inv ▷ S) ≫ (α_ (P ⊗ Q) R S).hom =
      (α_ P (Q ⊗ R) S).hom ≫ P ◁ (α_ Q R S).hom ≫
        (α_ P Q (R ⊗ S)).inv := by monoidal
  rw [← Category.assoc, ← Category.assoc, h]
  simp only [Category.assoc]

/-- Prefixing an actual right module uses the original opposite-module tensor functor. -/
def prefixRight (D : C) [MonObj D] (P : C) (M : RightModuleFree.Carrier D) :
    RightModuleFree.Carrier D :=
  RightModuleFree.unmopModule D
    (Mod.AmbientTensor.rightModule (mop D) (mop P) (RightModuleFree.mopModule D M))

/-- The entire original right action is retained on the last factor. -/
theorem prefixRight_action (D : C) [MonObj D] (P : C) (M : RightModuleFree.Carrier D) :
    (prefixRight D P M).mod.smul = (α_ P M.X D).hom ≫ P ◁ M.mod.smul := rfl

/-- All original coefficient and right-module maps are retained. -/
def prefixRightMap (D : C) [MonObj D] {P P' : C} (f : P ⟶ P')
    {M M' : RightModuleFree.Carrier D} (g : M ⟶ M') :
    prefixRight D P M ⟶ prefixRight D P' M' :=
  (RightModuleFree.unmopModules D).map
    (Mod.AmbientTensor.rightMap (mop D) f.mop ((RightModuleFree.mopModules D).map g))

/-- The full prefix map is the literal original ambient tensor map. -/
theorem prefixRightMap_hom (D : C) [MonObj D] {P P' : C} (f : P ⟶ P')
    {M M' : RightModuleFree.Carrier D} (g : M ⟶ M') :
    (prefixRightMap D f g).hom = f ⊗ₘ g.hom := rfl

/-- The original associator is an isomorphism of the complete right modules. -/
def prefixAssociateIso (D : C) [MonObj D] (P Q : C) (M : RightModuleFree.Carrier D) :
    prefixRight D (P ⊗ Q) M ≅ prefixRight D P (prefixRight D Q M) :=
  ((RightModuleFree.unmopModules D).mapIso
    (Mod.AmbientTensor.rightAssociateIso (mop D) (mop Q) (mop P)
      (RightModuleFree.mopModule D M))).symm

/-- The prefix association retains the original ambient associator. -/
theorem prefixAssociateIso_hom (D : C) [MonObj D] (P Q : C)
    (M : RightModuleFree.Carrier D) :
    (prefixAssociateIso D P Q M).hom.hom = (α_ P Q M.X).hom := rfl

/-- The original bare tensor has exactly its independent outer algebra actions. -/
def object (A D : Mon C) (N : Mod C A.X) (M : RightModuleFree.Carrier D.X) : Bimod A D := by
  let L := Mod.AmbientTensor.rightModule A.X M.X N
  let R := prefixRight D.X N.X M
  letI : ModObj A.X L.X := L.mod
  letI : ModObj (mop D.X) R.X := R.mod
  refine
    { X := N.X ⊗ M.X
      actLeft := L.mod.smul
      actRight := R.mod.smul
      one_actLeft := ModObj.one_smul_self A.X L.X
      left_assoc := ModObj.mul_smul_self A.X L.X
      actRight_one := ModObj.one_smul (M := mop D.X) R.X
      right_assoc := ModObj.mul_smul (M := mop D.X) R.X
      middle_assoc := ?_ }
  change ((α_ A.X N.X M.X).inv ≫ N.mod.smul ▷ M.X) ▷ D.X ≫
      ((α_ N.X M.X D.X).hom ≫ N.X ◁ M.mod.smul) = _
  exact action_commute A.X N.X M.X D.X N.mod.smul M.mod.smul

/-- No unit factor, quotient or original component is erased from the bare carrier. -/
theorem object_X (A D : Mon C) (N : Mod C A.X) (M : RightModuleFree.Carrier D.X) :
    (object A D N M).X = N.X ⊗ M.X := rfl

/-- Both original maps are actual morphisms for both original outer actions. -/
def map (A D : Mon C) {N N' : Mod C A.X} {M M' : RightModuleFree.Carrier D.X}
    (f : N ⟶ N') (g : M ⟶ M') : object A D N M ⟶ object A D N' M' where
  hom := f.hom ⊗ₘ g.hom
  left_act_hom := (Mod.AmbientTensor.rightMap A.X g.hom f).isModHom.smul_hom
  right_act_hom := (prefixRightMap D.X f.hom g).isModHom.smul_hom

/-- The outer map keeps both original carrier maps in their original order. -/
theorem map_hom (A D : Mon C) {N N' : Mod C A.X} {M M' : RightModuleFree.Carrier D.X}
    (f : N ⟶ N') (g : M ⟶ M') : (map A D f g).hom = f.hom ⊗ₘ g.hom := rfl

/-- Both original outer factors vary in the same actual bare-tensor functor. -/
def functor (A D : Mon C) : Mod C A.X × RightModuleFree.Carrier D.X ⥤ Bimod A D where
  obj X := object A D X.1 X.2
  map f := map A D f.1 f.2
  map_id X := by
    apply Bimod.hom_ext
    change (𝟙 X.1.X) ⊗ₘ (𝟙 X.2.X) = 𝟙 (X.1.X ⊗ X.2.X)
    simp only [id_tensorHom_id]
  map_comp f g := by
    apply Bimod.hom_ext
    change (f.1.hom ≫ g.1.hom) ⊗ₘ (f.2.hom ≫ g.2.hom) =
      (f.1.hom ⊗ₘ f.2.hom) ≫ (g.1.hom ⊗ₘ g.2.hom)
    exact (tensorHom_comp_tensorHom _ _ _ _).symm

/-- Fixing the last factor retains every original first-factor module map. -/
def rightFunctor (A D : Mon C) (M : RightModuleFree.Carrier D.X) : Mod C A.X ⥤ Bimod A D :=
  (Functor.curry.obj (functor A D)).flip.obj M

/-- The fixed-last-factor map is the literal original right whiskering. -/
theorem rightFunctor_map_hom (A D : Mon C) (M : RightModuleFree.Carrier D.X)
    {N N' : Mod C A.X} (f : N ⟶ N') :
    ((rightFunctor A D M).map f).hom = f.hom ▷ M.X := by
  change f.hom ⊗ₘ (𝟙 M.X) = _
  simp only [tensorHom_id]

/-- The original associator simultaneously preserves both outer algebra actions. -/
def associateIso (A D : Mon C) (P : C) (N : Mod C A.X)
    (M : RightModuleFree.Carrier D.X) :
    object A D (Mod.AmbientTensor.rightModule A.X P N) M ≅
      object A D N (prefixRight D.X P M) :=
  Bimod.isoOfIso (α_ N.X P M.X)
    (Mod.AmbientTensor.rightAssociateIso A.X P M.X N).hom.isModHom.smul_hom
    (prefixAssociateIso D.X N.X P M).hom.isModHom.smul_hom

/-- The whole outer-action comparison is the original associator, on all coefficients. -/
theorem associateIso_hom (A D : Mon C) (P : C) (N : Mod C A.X)
    (M : RightModuleFree.Carrier D.X) :
    (associateIso A D P N M).hom.hom = (α_ N.X P M.X).hom := rfl

/-- The original left action is a morphism for the original last right action. -/
def leftActionRightMap {B D : Mon C} (M : Bimod B D) :
    prefixRight D.X B.X (toRightModule M) ⟶ toRightModule M :=
  Mod.Hom.mk' M.actLeft (by
    change ((α_ B.X M.X D.X).hom ≫ B.X ◁ M.actRight) ≫ M.actLeft =
      (M.actLeft ▷ D.X) ≫ M.actRight
    exact (Category.assoc _ _ _).trans M.middle_assoc.symm)

/-- Its entire carrier map is the literal original left action. -/
theorem leftActionRightMap_hom {B D : Mon C} (M : Bimod B D) :
    (leftActionRightMap M).hom = M.actLeft := rfl

/-- The middle algebra action contracts the bare tensor while preserving both outer actions. -/
def contract (A B D : Mon C) (N : Mod C A.X) (M : Bimod B D) :
    object A D (Mod.AmbientTensor.rightModule A.X B.X N) (toRightModule M) ⟶
      object A D N (toRightModule M) :=
  (associateIso A D B.X N (toRightModule M)).hom ≫
    map A D (𝟙 N) (leftActionRightMap M)

/-- The actual contraction is the original associator followed by the original left action. -/
theorem contract_hom (A B D : Mon C) (N : Mod C A.X) (M : Bimod B D) :
    (contract A B D N M).hom = (α_ N.X B.X M.X).hom ≫ N.X ◁ M.actLeft := by
  rw [contract, Bimod.comp_hom', associateIso_hom, map_hom,
    Mod.id_hom', leftActionRightMap_hom]
  change (α_ N.X B.X M.X).hom ≫ (𝟙 N.X ⊗ₘ M.actLeft) =
    (α_ N.X B.X M.X).hom ≫ N.X ◁ M.actLeft
  rw [id_tensorHom]

end Bimod.OuterTensor
