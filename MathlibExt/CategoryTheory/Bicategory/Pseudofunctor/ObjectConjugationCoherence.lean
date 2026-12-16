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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.ObjectUnitInsertion
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Coherence of the original object-conjugation caps

The composition pasting inserts the given middle object unit.
Its associativity is the native naturality of the other unit insertion.
Its two unitor equations are the two actual given object triangles.
These equations retain the original complete cap Isos and every weak
associator and unitor.
-/

@[expose] public section

set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace CategoryTheory.Pseudofunctor

open Category Bicategory

universe uB vB wB

variable {B : Type uB} [Bicategory.{wB, vB} B]
  {x y z t x₁ y₁ z₁ t₁ : B}

/-- Naturality in an entire first-variable Iso retains both directions of its original endpoint whiskers. -/
theorem conjugationComposition_iso_naturality_left
    (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) {f f' : x ⟶ y}
    (X : f ≅ f') (g : y ⟶ z) :
    whiskerLeftIso I.inv (whiskerRightIso (whiskerRightIso X g) K.hom) ≪≫
        conjugationComposition I J K f' g =
      conjugationComposition I J K f g ≪≫
        whiskerRightIso (whiskerLeftIso I.inv (whiskerRightIso X J.hom))
          (J.inv ≫ (g ≫ K.hom)) := by
  apply Iso.ext
  exact conjugationComposition_naturality_left I J K X.hom g

/-- The whole other-variable naturality retains the same selected unit and both original Iso directions. -/
theorem conjugationComposition_iso_naturality_right
    (I : x ≌ x₁) (J : y ≌ y₁) (K : z ≌ z₁) (f : x ⟶ y)
    {g g' : y ⟶ z} (X : g ≅ g') :
    whiskerLeftIso I.inv (whiskerRightIso (whiskerLeftIso f X) K.hom) ≪≫
        conjugationComposition I J K f g' =
      conjugationComposition I J K f g ≪≫
        whiskerLeftIso (I.inv ≫ (f ≫ J.hom))
          (whiskerLeftIso J.inv (whiskerRightIso X K.hom)) := by
  apply Iso.ext
  exact conjugationComposition_naturality_right I J K f X.hom

/-- The actual identity pasting contracts the given object counit. -/
def conjugationIdentity (E : x ≌ x₁) : E.inv ≫ (𝟙 x ≫ E.hom) ≅ 𝟙 x₁ :=
  whiskerLeftIso E.inv (λ_ E.hom) ≪≫ E.counit

/-- The inverse-arrow triangle as its explicit whole original three-factor pasting. -/
def conjugationRightTriangle (E : x ≌ x₁) : E.inv ≫ 𝟙 x ≅ 𝟙 x₁ ≫ E.inv :=
  whiskerLeftIso E.inv E.unit ≪≫ (α_ E.inv E.hom E.inv).symm ≪≫
    whiskerRightIso E.counit E.inv

/-- This whole triangle is the right triangle of the same given object record. -/
theorem conjugationRightTriangle_eq (E : x ≌ x₁) :
    conjugationRightTriangle E = ρ_ E.inv ≪≫ (λ_ E.inv).symm := by
  calc
    conjugationRightTriangle E = rightZigzagIso E.unit E.counit := by
      apply Iso.ext
      dsimp only [conjugationRightTriangle, rightZigzagIso, bicategoricalIsoComp]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = _ := E.right_triangle

/-- The forward-arrow triangle retains the same unit and counit in their other prescribed order. -/
def conjugationLeftTriangle (E : x ≌ x₁) : 𝟙 x ≫ E.hom ≅ E.hom ≫ 𝟙 x₁ :=
  whiskerRightIso E.unit E.hom ≪≫ α_ E.hom E.inv E.hom ≪≫
    whiskerLeftIso E.hom E.counit

/-- The entire forward triangle is the actual left triangle of the same given adjunction. -/
theorem conjugationLeftTriangle_eq (E : x ≌ x₁) :
    conjugationLeftTriangle E = λ_ E.hom ≪≫ (ρ_ E.hom).symm := by
  calc
    conjugationLeftTriangle E = leftZigzagIso E.unit E.counit := by
      apply Iso.ext
      dsimp only [conjugationLeftTriangle, leftZigzagIso, bicategoricalIsoComp]
      simp only [Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, whiskerRightIso_hom]
      bicategory
    _ = _ := E.left_triangle

/-- The whole left unitor law is the original inverse-object triangle with its two actual weak bookends. -/
theorem conjugationComposition_leftUnitor (I : x ≌ x₁) (K : z ≌ z₁) (f : x ⟶ z) :
    whiskerLeftIso I.inv (whiskerRightIso (λ_ f) K.hom) =
      conjugationComposition I I K (𝟙 x) f ≪≫
        whiskerRightIso (conjugationIdentity I) (I.inv ≫ (f ≫ K.hom)) ≪≫
          λ_ (I.inv ≫ (f ≫ K.hom)) := by
  symm
  calc
    _ = whiskerLeftIso I.inv (α_ (𝟙 x) f K.hom) ≪≫
        (α_ I.inv (𝟙 x) (f ≫ K.hom)).symm ≪≫
        whiskerRightIso (conjugationRightTriangle I) (f ≫ K.hom) ≪≫
        α_ (𝟙 x₁) I.inv (f ≫ K.hom) ≪≫ λ_ (I.inv ≫ (f ≫ K.hom)) := by
      apply Iso.ext
      dsimp only [conjugationComposition, objectUnitInsertion, conjugationIdentity,
        conjugationRightTriangle]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [conjugationRightTriangle_eq]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory

/-- The other whole unitor equation keeps the original forward-object triangle and its actual weak bookends. -/
theorem conjugationComposition_rightUnitor (I : x ≌ x₁) (K : z ≌ z₁) (f : x ⟶ z) :
    whiskerLeftIso I.inv (whiskerRightIso (ρ_ f) K.hom) =
      conjugationComposition I K K f (𝟙 z) ≪≫
        whiskerLeftIso (I.inv ≫ (f ≫ K.hom)) (conjugationIdentity K) ≪≫
          ρ_ (I.inv ≫ (f ≫ K.hom)) := by
  symm
  calc
    _ = whiskerLeftIso I.inv (α_ f (𝟙 z) K.hom) ≪≫
        whiskerLeftIso I.inv (whiskerLeftIso f (conjugationLeftTriangle K)) ≪≫
        whiskerLeftIso I.inv (α_ f K.hom (𝟙 z₁)).symm ≪≫
        (α_ I.inv (f ≫ K.hom) (𝟙 z₁)).symm ≪≫ ρ_ (I.inv ≫ (f ≫ K.hom)) := by
      apply Iso.ext
      dsimp only [conjugationComposition, objectUnitInsertion, conjugationIdentity,
        conjugationLeftTriangle]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory
    _ = _ := by
      rw [conjugationLeftTriangle_eq]
      apply Iso.ext
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory

/-- Both complete middle units satisfy the actual weak associator equation by native insertion naturality. -/
theorem conjugationComposition_associator (I : x ≌ x₁) (J : y ≌ y₁)
    (K : z ≌ z₁) (L : t ≌ t₁) (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ t) :
    whiskerLeftIso I.inv (whiskerRightIso (α_ f g h) L.hom) ≪≫
        conjugationComposition I J L f (g ≫ h) ≪≫
        whiskerLeftIso (I.inv ≫ (f ≫ J.hom)) (conjugationComposition J K L g h) =
      conjugationComposition I K L (f ≫ g) h ≪≫
        whiskerRightIso (conjugationComposition I J K f g) (K.inv ≫ (h ≫ L.hom)) ≪≫
          α_ (I.inv ≫ (f ≫ J.hom)) (J.inv ≫ (g ≫ K.hom)) (K.inv ≫ (h ≫ L.hom)) := by
  let R := h ≫ L.hom
  let firstJ : f ≫ (g ≫ R) ≅
      (f ≫ J.hom) ≫ (J.inv ≫ ((g ≫ K.hom) ≫ (K.inv ≫ R))) :=
    objectUnitInsertion J f (g ≫ R) ≪≫
      whiskerLeftIso (f ≫ J.hom) (whiskerLeftIso J.inv (objectUnitInsertion K g R))
  let firstK : f ≫ (g ≫ R) ≅
      (f ≫ J.hom) ≫ (J.inv ≫ ((g ≫ K.hom) ≫ (K.inv ≫ R))) :=
    whiskerLeftIso f (objectUnitInsertion K g R) ≪≫
      objectUnitInsertion J f ((g ≫ K.hom) ≫ (K.inv ≫ R))
  have hOrder : firstK = firstJ := by
    apply Iso.ext
    exact objectUnitInsertion_naturality_right J f (objectUnitInsertion K g R).hom
  let before : I.inv ≫ (((f ≫ g) ≫ h) ≫ L.hom) ≅ I.inv ≫ (f ≫ (g ≫ R)) :=
    whiskerLeftIso I.inv (α_ (f ≫ g) h L.hom) ≪≫ whiskerLeftIso I.inv (α_ f g R)
  let after : I.inv ≫ ((f ≫ J.hom) ≫ (J.inv ≫ ((g ≫ K.hom) ≫ (K.inv ≫ R)))) ≅
      (I.inv ≫ (f ≫ J.hom)) ≫ ((J.inv ≫ (g ≫ K.hom)) ≫ (K.inv ≫ R)) :=
    whiskerLeftIso I.inv
        (whiskerLeftIso (f ≫ J.hom) (α_ J.inv (g ≫ K.hom) (K.inv ≫ R)).symm) ≪≫
      (α_ I.inv (f ≫ J.hom) ((J.inv ≫ (g ≫ K.hom)) ≫ (K.inv ≫ R))).symm
  calc
    _ = before ≪≫ whiskerLeftIso I.inv firstJ ≪≫ after := by
      apply Iso.ext
      dsimp only [before, after, firstJ, R, conjugationComposition, objectUnitInsertion]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory
    _ = before ≪≫ whiskerLeftIso I.inv firstK ≪≫ after := by rw [hOrder]
    _ = _ := by
      apply Iso.ext
      dsimp only [before, after, firstK, R, conjugationComposition, objectUnitInsertion]
      simp only [Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv,
        whiskerLeftIso_hom, whiskerLeftIso_inv, whiskerRightIso_hom, whiskerRightIso_inv]
      bicategory

end CategoryTheory.Pseudofunctor
