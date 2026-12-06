/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Codex
module

public import MathlibExt.CategoryTheory.Monoidal.Mod
public import MathlibExt.CategoryTheory.Monoidal.Mod.UnderlyingIso

/-!
# Ambient right tensors of associative modules

The original module action remains on the first tensor factor. All coefficient
and module maps, associators and unit maps are actual module morphisms.
No braiding, commutativity, model or weak-equivalence premise is required.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u v

open CategoryTheory MonoidalCategory
open scoped CategoryTheory.MonObj

namespace CategoryTheory.Mod.AmbientTensor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  (A : C) [MonObj A]

/-- The original associative action on an ambient right tensor. -/
def rightAction (U : C) (M : Mod C A) : A ⊗ (M.X ⊗ U) ⟶ M.X ⊗ U :=
  (α_ A M.X U).inv ≫ (M.mod.smul ▷ U)

theorem rightAction_one (U : C) (M : Mod C A) :
    (η[A] ▷ (M.X ⊗ U)) ≫ rightAction A U M = (λ_ (M.X ⊗ U)).hom := by
  unfold rightAction
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight,
    ModObj.one_smul_self]
  monoidal

theorem rightAction_mul (U : C) (M : Mod C A) :
    (μ[A] ▷ (M.X ⊗ U)) ≫ rightAction A U M =
      (α_ A A (M.X ⊗ U)).hom ≫ (A ◁ rightAction A U M) ≫ rightAction A U M := by
  have hp : (α_ (A ⊗ A) M.X U).inv ≫ ((α_ A A M.X).hom ▷ U) =
      (α_ A A (M.X ⊗ U)).hom ≫ (A ◁ (α_ A M.X U).inv) ≫
        (α_ A (A ⊗ M.X) U).inv := by monoidal
  have hs : (α_ A (A ⊗ M.X) U).inv ≫ ((A ◁ M.mod.smul) ▷ U) =
      (A ◁ (M.mod.smul ▷ U)) ≫ (α_ A M.X U).inv :=
    (associator_inv_naturality_middle A M.mod.smul U).symm
  unfold rightAction
  calc
    _ = (α_ (A ⊗ A) M.X U).inv ≫
        (((μ[A] ▷ M.X) ≫ M.mod.smul) ▷ U) := by
      rw [comp_whiskerRight, ← associator_inv_naturality_left_assoc]
    _ = (α_ (A ⊗ A) M.X U).inv ≫
        (((α_ A A M.X).hom ≫ (A ◁ M.mod.smul) ≫ M.mod.smul) ▷ U) := by
      rw [ModObj.mul_smul_self]
    _ = ((α_ (A ⊗ A) M.X U).inv ≫ ((α_ A A M.X).hom ▷ U)) ≫
        ((A ◁ M.mod.smul) ▷ U) ≫ (M.mod.smul ▷ U) := by
      simp only [comp_whiskerRight, Category.assoc]
    _ = (α_ A A (M.X ⊗ U)).hom ≫ (A ◁ (α_ A M.X U).inv) ≫
        (α_ A (A ⊗ M.X) U).inv ≫ ((A ◁ M.mod.smul) ▷ U) ≫ (M.mod.smul ▷ U) := by
      rw [hp]
      simp only [Category.assoc]
    _ = _ := by
      rw [reassoc_of% hs]
      simp only [whiskerLeft_comp, Category.assoc]

/-- An actual module with carrier `M.X ⊗ U`, for an arbitrary associative A. -/
@[reducible]
def rightModule (U : C) (M : Mod C A) : Mod C A where
  X := M.X ⊗ U
  mod :=
    { smul := rightAction A U M
      one_smul := rightAction_one A U M
      mul_smul := rightAction_mul A U M }

@[simp]
theorem rightModule_smul (U : C) (M : Mod C A) :
    (rightModule A U M).mod.smul = (α_ A M.X U).inv ≫ (M.mod.smul ▷ U) := rfl

/-- Every original module map is linear on the ambient right tensor. -/
theorem rightModule_map_linear (U : C) {M N : Mod C A} (f : M ⟶ N) :
    (rightModule A U M).mod.smul ≫ (f.hom ▷ U) =
      (A ◁ (f.hom ▷ U)) ≫ (rightModule A U N).mod.smul := by
  simp only [rightModule_smul]
  simp only [Category.assoc]
  rw [← comp_whiskerRight, IsModHom.smul_hom]
  change (α_ A M.X U).inv ≫ (((A ◁ f.hom) ≫ N.mod.smul) ▷ U) = _
  rw [comp_whiskerRight, ← associator_inv_naturality_middle_assoc]

/-- Every original coefficient map is linear on the ambient right tensor. -/
theorem rightModule_coefficient_linear {U V : C} (a : U ⟶ V) (M : Mod C A) :
    (rightModule A U M).mod.smul ≫ (M.X ◁ a) =
      (A ◁ (M.X ◁ a)) ≫ (rightModule A V M).mod.smul := by
  simp only [rightModule_smul]
  simp only [Category.assoc]
  rw [← whisker_exchange]
  change (α_ A M.X U).inv ≫ ((A ⊗ M.X) ◁ a) ≫ (M.mod.smul ▷ V) = _
  rw [← associator_inv_naturality_right_assoc]

/-- The right-tensor map retains both the original module and coefficient maps. -/
def rightMap {U V : C} (a : U ⟶ V) {M N : Mod C A} (f : M ⟶ N) :
    rightModule A U M ⟶ rightModule A V N :=
  Mod.Hom.mk' (f.hom ⊗ₘ a) (by
    change (rightModule A U M).mod.smul ≫ (f.hom ⊗ₘ a) =
      (A ◁ (f.hom ⊗ₘ a)) ≫ (rightModule A V N).mod.smul
    rw [tensorHom_def]
    rw [← Category.assoc, rightModule_map_linear]
    rw [Category.assoc, rightModule_coefficient_linear]
    rw [whiskerLeft_comp]
    simp only [Category.assoc])

@[simp]
theorem rightMap_hom {U V : C} (a : U ⟶ V) {M N : Mod C A} (f : M ⟶ N) :
    (rightMap A a f).hom = f.hom ⊗ₘ a := rfl

@[simp]
theorem rightMap_id (U : C) (M : Mod C A) : rightMap A (𝟙 U) (𝟙 M) = 𝟙 _ := by
  apply Mod.hom_ext
  simp

@[simp]
theorem rightMap_comp {U V W : C} (a : U ⟶ V) (b : V ⟶ W)
    {M N P : Mod C A} (f : M ⟶ N) (g : N ⟶ P) :
    rightMap A (a ≫ b) (f ≫ g) = rightMap A a f ≫ rightMap A b g := by
  apply Mod.hom_ext
  simp only [rightMap_hom, Mod.comp_hom', tensorHom_comp_tensorHom]

/-- Ambient right tensoring is an actual functor on all associative modules. -/
def rightFunctor (U : C) : Mod C A ⥤ Mod C A where
  obj := rightModule A U
  map f := rightMap A (𝟙 U) f
  map_id M := rightMap_id A U M
  map_comp f g := by
    simpa only [Category.id_comp] using (rightMap_comp A (𝟙 U) (𝟙 U) f g)

@[simp]
theorem rightFunctor_map_hom (U : C) {M N : Mod C A} (f : M ⟶ N) :
    ((rightFunctor A U).map f).hom = f.hom ▷ U := by
  simp only [rightFunctor, rightMap_hom, tensorHom_id]

/-- The actual ambient associator is linear for the associative module action. -/
def rightAssociateIso (U V : C) (M : Mod C A) :
    rightModule A V (rightModule A U M) ≅ rightModule A (U ⊗ V) M :=
  Mod.isoOfUnderlyingIso (α_ M.X U V) (by
    have hp : (α_ A (M.X ⊗ U) V).inv ≫ ((α_ A M.X U).inv ▷ V) ≫
        (α_ (A ⊗ M.X) U V).hom =
      (A ◁ (α_ M.X U V).hom) ≫ (α_ A M.X (U ⊗ V)).inv := by monoidal
    change ((α_ A (M.X ⊗ U) V).inv ≫
        (((α_ A M.X U).inv ≫ (M.mod.smul ▷ U)) ▷ V)) ≫
          (α_ M.X U V).hom =
      (A ◁ (α_ M.X U V).hom) ≫ (α_ A M.X (U ⊗ V)).inv ≫
        (M.mod.smul ▷ (U ⊗ V))
    simp only [comp_whiskerRight, Category.assoc]
    rw [associator_naturality_left]
    change (α_ A (M.X ⊗ U) V).inv ≫ ((α_ A M.X U).inv ▷ V) ≫
        (α_ (A ⊗ M.X) U V).hom ≫ (M.mod.smul ▷ (U ⊗ V)) = _
    simpa only [Category.assoc] using
      congrArg (fun t => t ≫ (M.mod.smul ▷ (U ⊗ V))) hp)

@[simp]
theorem rightAssociateIso_hom (U V : C) (M : Mod C A) :
    (rightAssociateIso A U V M).hom.hom = (α_ M.X U V).hom := rfl

@[simp]
theorem rightAssociateIso_inv (U V : C) (M : Mod C A) :
    (rightAssociateIso A U V M).inv.hom = (α_ M.X U V).inv := rfl

/-- The full ambient unit isomorphism is linear on the original module. -/
def rightUnitIso (M : Mod C A) : rightModule A (𝟙_ C) M ≅ M :=
  Mod.isoOfUnderlyingIso (ρ_ M.X) (by
    have hp : (α_ A M.X (𝟙_ C)).inv ≫ (ρ_ (A ⊗ M.X)).hom =
        A ◁ (ρ_ M.X).hom := by monoidal
    change ((α_ A M.X (𝟙_ C)).inv ≫ (M.mod.smul ▷ (𝟙_ C))) ≫
        (ρ_ M.X).hom = (A ◁ (ρ_ M.X).hom) ≫ M.mod.smul
    rw [Category.assoc, rightUnitor_naturality]
    change (α_ A M.X (𝟙_ C)).inv ≫ (ρ_ (A ⊗ M.X)).hom ≫ M.mod.smul = _
    simpa only [Category.assoc] using congrArg (fun t => t ≫ M.mod.smul) hp)

@[simp]
theorem rightUnitIso_hom (M : Mod C A) :
    (rightUnitIso A M).hom.hom = (ρ_ M.X).hom := rfl

@[simp]
theorem rightUnitIso_inv (M : Mod C A) :
    (rightUnitIso A M).inv.hom = (ρ_ M.X).inv := rfl

/-- Every actual coefficient arrow is natural on all original module arrows. -/
def rightCoefficientNatTrans {U V : C} (a : U ⟶ V) :
    rightFunctor A U ⟶ rightFunctor A V where
  app M := rightMap A a (𝟙 M)
  naturality {M N} f := by
    apply Mod.hom_ext
    simp only [Mod.comp_hom', rightFunctor_map_hom, rightMap_hom, Mod.id_hom', id_tensorHom]
    exact (whisker_exchange f.hom a).symm

/-- A coefficient isomorphism gives the original whole natural tensor isomorphism. -/
def rightCoefficientNatIso {U V : C} (e : U ≅ V) :
    rightFunctor A U ≅ rightFunctor A V where
  hom := rightCoefficientNatTrans A e.hom
  inv := rightCoefficientNatTrans A e.inv
  hom_inv_id := by
    apply NatTrans.ext
    funext M
    apply Mod.hom_ext
    simp only [NatTrans.comp_app, rightCoefficientNatTrans, Mod.comp_hom', rightMap_hom,
      Mod.id_hom', id_tensorHom, NatTrans.id_app]
    simp
    rfl
  inv_hom_id := by
    apply NatTrans.ext
    funext M
    apply Mod.hom_ext
    simp only [NatTrans.comp_app, rightCoefficientNatTrans, Mod.comp_hom', rightMap_hom,
      Mod.id_hom', id_tensorHom, NatTrans.id_app]
    simp
    rfl

/-- Association is natural on all actual associative modules. -/
def rightAssociateNatIso (U V : C) :
    rightFunctor A U ⋙ rightFunctor A V ≅ rightFunctor A (U ⊗ V) :=
  NatIso.ofComponents (rightAssociateIso A U V) (fun {M N} f => by
    apply Mod.hom_ext
    simp only [Mod.comp_hom', Functor.comp_map, rightFunctor_map_hom, rightAssociateIso_hom]
    exact associator_naturality_left f.hom U V)

/-- The original right unit is natural on the entire actual module category. -/
def rightUnitNatIso : rightFunctor A (𝟙_ C) ≅ 𝟭 (Mod C A) :=
  NatIso.ofComponents (rightUnitIso A) (fun {M N} f => by
    apply Mod.hom_ext
    simp only [Mod.comp_hom', rightFunctor_map_hom, rightUnitIso_hom, Functor.id_map]
    exact rightUnitor_naturality f.hom)


end CategoryTheory.Mod.AmbientTensor
