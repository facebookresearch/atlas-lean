/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.UnboundedRightDerived
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Coefficient-natural native unbounded right-derived maps

An actual natural transformation between additive coefficient functors gives
its original cochain natural transformation and the native universal map on
the unbounded right-derived functors. The actual native unit factor records
the original coefficient map. Native universal identity and composition laws
make right derivation a functor on the actual category of additive functors.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.UnboundedRightDerivedNatTrans

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasCountableProducts C] [CountableAB4Star C] [HasDerivedCategory C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  {F G H : C ⥤ D} [F.Additive] [G.Additive] [H.Additive]

def strictMap (τ : F ⟶ G) : UnboundedRightDerived.strictQ F ⟶ UnboundedRightDerived.strictQ G :=
  Functor.whiskerRight (τ.mapHomologicalComplex (ComplexShape.up ℤ)) DerivedCategory.Q

@[simp]
theorem strictMap_id (F : C ⥤ D) [F.Additive] : strictMap (𝟙 F) = 𝟙 (UnboundedRightDerived.strictQ F) := by
  ext I
  simp only [strictMap, NatTrans.mapHomologicalComplex_id, Functor.whiskerRight_app,
    NatTrans.id_app, Functor.map_id]

@[simp]
theorem strictMap_comp (τ : F ⟶ G) (σ : G ⟶ H) : strictMap (τ ≫ σ) = strictMap τ ≫ strictMap σ := by
  ext I
  simp only [strictMap, NatTrans.mapHomologicalComplex_comp, Functor.whiskerRight_app,
    NatTrans.comp_app, Functor.map_comp]

/-- The map is the actual native universal right-derived natural transformation. -/
def map (τ : F ⟶ G) : UnboundedRightDerived.functor F ⟶ UnboundedRightDerived.functor G :=
  Functor.rightDerivedNatTrans (UnboundedRightDerived.functor F) (UnboundedRightDerived.functor G)
    (UnboundedRightDerived.unitNat F) (UnboundedRightDerived.unitNat G)
    (UnboundedInjectiveModels.W (C := C)) (strictMap τ)

@[reassoc]
theorem unit_factor (τ : F ⟶ G) (I : CochainComplex C ℤ) :
    UnboundedRightDerived.unit F I ≫ (map τ).app (DerivedCategory.Q.obj I) =
      DerivedCategory.Q.map ((τ.mapHomologicalComplex (ComplexShape.up ℤ)).app I) ≫
        UnboundedRightDerived.unit G I :=
  Functor.rightDerivedNatTrans_app (UnboundedRightDerived.functor F) (UnboundedRightDerived.functor G)
    (UnboundedRightDerived.unitNat F) (UnboundedRightDerived.unitNat G)
    (UnboundedInjectiveModels.W (C := C)) (strictMap τ) I

@[simp]
theorem map_id (F : C ⥤ D) [F.Additive] : map (𝟙 F) = 𝟙 (UnboundedRightDerived.functor F) := by
  rw [map, strictMap_id, Functor.rightDerivedNatTrans_id]

@[reassoc]
theorem map_comp (τ : F ⟶ G) (σ : G ⟶ H) : map (τ ≫ σ) = map τ ≫ map σ := by
  rw [map, strictMap_comp, ← Functor.rightDerivedNatTrans_comp] <;> rfl

@[reassoc]
theorem map_naturality (τ : F ⟶ G) {X Y : DerivedCategory C} (f : X ⟶ Y) :
    (UnboundedRightDerived.functor F).map f ≫ (map τ).app Y =
      (map τ).app X ≫ (UnboundedRightDerived.functor G).map f := (map τ).naturality f

def additiveProperty : ObjectProperty (C ⥤ D) := fun F => F.Additive
abbrev AdditiveFunctors := (additiveProperty (C := C) (D := D)).FullSubcategory

instance object_additive (F : AdditiveFunctors (C := C) (D := D)) : F.obj.Additive := F.property

/-- The native identity/composition laws give an actual derived-functor assignment. -/
def assignment : AdditiveFunctors (C := C) (D := D) ⥤ (DerivedCategory C ⥤ DerivedCategory D) where
  obj F := UnboundedRightDerived.functor F.obj
  map τ := map τ.hom
  map_id F := map_id F.obj
  map_comp τ σ := map_comp τ.hom σ.hom

end CochainComplex.UnboundedRightDerivedNatTrans
