/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua
-/
module

public import MathlibExt.CategoryTheory.Bicategory.Biequivalence
public import MathlibExt.CategoryTheory.Bicategory.Biequivalence.Inverse.Pseudofunctor
public import MathlibExt.CategoryTheory.Bicategory.Equivalence.Specified.Transport

/-!
# Chosen inverse unit data

The chosen source objects, point equivalences, image comparisons, and
naturality isomorphisms for the forward unit comparison.
-/

@[expose] public section

namespace CategoryTheory.Pseudofunctor.IsBiequivalence

open Bicategory

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {B : Type u₁} [Bicategory.{w₁, v₁} B]
  {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {F : B ⥤ᵖ C}

/-- The actual specified reflection of the chosen image equivalence over F b. -/
noncomputable def unitPointSpecified (hF : F.IsBiequivalence) (b : B) :
    Bicategory.SpecifiedEquivalence
      ((inversePseudofunctor hF).obj (F.obj b)) b := by
  change Bicategory.SpecifiedEquivalence (objPreimage hF (F.obj b)) b
  exact F.reflectSpecifiedEquivalence hF.isLocalBiequivalence
    (objObjPreimageEquivalence hF (F.obj b)).toSpecified

/-- The reflected point equivalence. Its counit is the actual counit selected
by adjointification; its hom, inverse, and unit remain the raw reflected data. -/
noncomputable def unitPointEquivalence (hF : F.IsBiequivalence) (b : B) :
    (inversePseudofunctor hF).obj (F.obj b) ≌ b :=
  (unitPointSpecified hF b).adjointify

@[simp]
theorem unitPointEquivalence_hom (hF : F.IsBiequivalence) (b : B) :
    (unitPointEquivalence hF b).hom = (unitPointSpecified hF b).hom :=
  rfl

@[simp]
theorem unitPointEquivalence_inv (hF : F.IsBiequivalence) (b : B) :
    (unitPointEquivalence hF b).inv = (unitPointSpecified hF b).inv :=
  rfl

@[simp]
theorem unitPointEquivalence_unit (hF : F.IsBiequivalence) (b : B) :
    (unitPointEquivalence hF b).unit = (unitPointSpecified hF b).unit :=
  rfl

/-- Image comparison for the reflected forward cell. -/
noncomputable def unitPointHomImageIso
    (hF : F.IsBiequivalence) (b : B) :
    F.map (unitPointEquivalence hF b).hom ≅
      (objObjPreimageEquivalence hF (F.obj b)).hom := by
  change F.map
      (F.reflectSpecifiedEquivalence hF.isLocalBiequivalence
        (objObjPreimageEquivalence hF (F.obj b)).toSpecified).hom ≅
    (objObjPreimageEquivalence hF (F.obj b)).hom
  exact F.reflectSpecifiedEquivalenceHomIso hF.isLocalBiequivalence
    (objObjPreimageEquivalence hF (F.obj b)).toSpecified

/-- Image comparison for the reflected inverse cell. -/
noncomputable def unitPointInvImageIso
    (hF : F.IsBiequivalence) (b : B) :
    F.map (unitPointEquivalence hF b).inv ≅
      (objObjPreimageEquivalence hF (F.obj b)).inv := by
  change F.map
      (F.reflectSpecifiedEquivalence hF.isLocalBiequivalence
        (objObjPreimageEquivalence hF (F.obj b)).toSpecified).inv ≅
    (objObjPreimageEquivalence hF (F.obj b)).inv
  exact F.reflectSpecifiedEquivalenceInvIso hF.isLocalBiequivalence
    (objObjPreimageEquivalence hF (F.obj b)).toSpecified

/-- The future unit naturality Iso after applying F, with all six chosen
comparison factors retained. -/
noncomputable def unitNaturalityImageIso
    (hF : F.IsBiequivalence) {b b' : B} (f : b ⟶ b') :
    let G := inversePseudofunctor hF
    F.map (G.map (F.map f) ≫ (unitPointEquivalence hF b').hom) ≅
      F.map ((unitPointEquivalence hF b).hom ≫ f) := by
  let G := inversePseudofunctor hF
  let eb := objObjPreimageEquivalence hF (F.obj b)
  let eb' := objObjPreimageEquivalence hF (F.obj b')
  let p := G.map (F.map f)
  let s := (unitPointEquivalence hF b).hom
  let s' := (unitPointEquivalence hF b').hom
  let Wf := (homTransport hF (F.obj b) (F.obj b')).obj (F.map f)
  exact
    F.mapComp p s' ≪≫
      Bicategory.whiskerRightIso (inversePrelaxMapIso hF (F.map f))
        (F.map s') ≪≫
      Bicategory.whiskerLeftIso Wf (unitPointHomImageIso hF b') ≪≫
      Bicategory.SpecifiedEquivalence.transportCounitIso
        eb.toSpecified eb'.toSpecified (F.map f) ≪≫
      Bicategory.whiskerRightIso (unitPointHomImageIso hF b).symm
        (F.map f) ≪≫
      (F.mapComp s f).symm

/-- Hom word of the complete six-stage image naturality Iso. -/
@[simp]
theorem unitNaturalityImageIso_hom
    (hF : F.IsBiequivalence) {b b' : B} (f : b ⟶ b') :
    let G := inversePseudofunctor hF
    let eb := objObjPreimageEquivalence hF (F.obj b)
    let eb' := objObjPreimageEquivalence hF (F.obj b')
    let p := G.map (F.map f)
    let s := (unitPointEquivalence hF b).hom
    let s' := (unitPointEquivalence hF b').hom
    let Wf := (homTransport hF (F.obj b) (F.obj b')).obj (F.map f)
    (unitNaturalityImageIso hF f).hom =
      (F.mapComp p s').hom ≫
        ((inversePrelaxMapIso hF (F.map f)).hom ▷ F.map s') ≫
        (Wf ◁ (unitPointHomImageIso hF b').hom) ≫
        (Bicategory.SpecifiedEquivalence.transportCounitIso
          eb.toSpecified eb'.toSpecified (F.map f)).hom ≫
        ((unitPointHomImageIso hF b).inv ▷ F.map f) ≫
        (F.mapComp s f).inv :=
  rfl

/-- The source-category unit naturality Iso is the fully faithful preimage of
the checked six-stage image Iso. -/
noncomputable def unitNaturalityIso
    (hF : F.IsBiequivalence) {b b' : B} (f : b ⟶ b') :
    let G := inversePseudofunctor hF
    G.map (F.map f) ≫ (unitPointEquivalence hF b').hom ≅
      (unitPointEquivalence hF b).hom ≫ f := by
  let G := inversePseudofunctor hF
  let sigma := G.obj (F.obj b)
  let H := F.toPrelaxFunctor.mapFunctor sigma b'
  let _ : H.IsEquivalence := hF.mapFunctor_isEquivalence sigma b'
  let FF := Functor.FullyFaithful.ofFullyFaithful H
  exact FF.preimageIso (unitNaturalityImageIso hF f)

/-- Mapping the lifted naturality hom recovers the complete six-stage image
comparison, not merely an isomorphic replacement. -/
@[simp]
theorem unitNaturalityIso_hom_map
    (hF : F.IsBiequivalence) {b b' : B} (f : b ⟶ b') :
    F.map₂ (unitNaturalityIso hF f).hom =
      (unitNaturalityImageIso hF f).hom := by
  let G := inversePseudofunctor hF
  let sigma := G.obj (F.obj b)
  let H := F.toPrelaxFunctor.mapFunctor sigma b'
  let _ : H.IsEquivalence := hF.mapFunctor_isEquivalence sigma b'
  let FF := Functor.FullyFaithful.ofFullyFaithful H
  change H.map (FF.preimage (unitNaturalityImageIso hF f).hom) =
    (unitNaturalityImageIso hF f).hom
  exact FF.map_preimage _

end CategoryTheory.Pseudofunctor.IsBiequivalence
