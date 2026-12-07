/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.WhiskeringTransportEqualities

/-!
# Ordinary clients of whole whiskering equality comparisons

All four bicategories retain independent universe triples and may be weak.
The existing full comparison Isos and both component directions are retained;
no independent pointwise family is substituted for a native modification.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.StrongTrans.Tests.WhiskeringEqualityImportIntegrity

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

example {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    {η θ : F₁ ⟶ G₁} (e : η ≅ θ) (a : A) :
    HEq ((transportIsoEndpoints hF hG
      (transportEndpoints_heq hF hG _).symm
      (transportEndpoints_heq hF hG _).symm e).hom.as.app a) (e.hom.as.app a) :=
  transportIsoEndpoints_hom_app_heq hF hG e a

example {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (η : F₁ ⟶ G₁) (θ : F₀ ⟶ G₀) (h : HEq η θ) (a : A) :
    HEq ((eqToIso (eq_of_heq ((transportEndpoints_heq hF hG η).symm.trans h))).hom.as.app a)
      (𝟙 (θ.app a)) :=
  transportEqIso_hom_app_heq hF hG η θ h a

example {F₀ F₁ G₀ G₁ : A ⥤ᵖ B} (hF : F₀ = F₁) (hG : G₀ = G₁)
    (η : F₁ ⟶ G₁) (θ : F₀ ⟶ G₀) (h : HEq η θ) (a : A) :
    HEq ((eqToIso (eq_of_heq ((transportEndpoints_heq hF hG η).symm.trans h))).inv.as.app a)
      (𝟙 (θ.app a)) :=
  transportEqIso_inv_app_heq hF hG η θ h a

example {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (h : η = θ) (e : η ≅ θ)
    (he : ∀ a, HEq (e.hom.as.app a) (𝟙 (η.app a))) : e = eqToIso h :=
  iso_eq_eqToIso h e he

example {F G : A ⥤ᵖ B} {η θ : F ⟶ G} (h : η = θ) (e : η ≅ θ)
    (he : ∀ a, HEq (e.hom.as.app a) (𝟙 (η.app a))) (a : A) :
    HEq (e.inv.as.app a) (𝟙 (η.app a)) :=
  iso_inv_component h e he a

example {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((rightComposite η L Q).hom.as.app a) (𝟙 (Q.map (L.map (η.app a)))) :=
  rightComposite_hom_app_heq η L Q a

example {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((rightComposite η L Q).inv.as.app a) (𝟙 (Q.map (L.map (η.app a)))) :=
  rightComposite_inv_app_heq η L Q a

example {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((mixed η K Q).hom.as.app a) (𝟙 (Q.map (η.app (K.obj a)))) :=
  mixed_hom_app_heq η K Q a

example {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) (a : A) :
    HEq ((mixed η K Q).inv.as.app a) (𝟙 (Q.map (η.app (K.obj a)))) :=
  mixed_inv_app_heq η K Q a

example {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) :
    pfWhiskerRight (pfWhiskerRight η L) Q =
      transportEndpoints (comp_assoc F L Q) (comp_assoc G L Q)
        (pfWhiskerRight η (L.comp Q)) :=
  rightComposite_eq η L Q

example {F G : A ⥤ᵖ B} (η : F ⟶ G) (L : B ⥤ᵖ C) (Q : C ⥤ᵖ D) :
    rightComposite η L Q = eqToIso (rightComposite_eq η L Q) :=
  rightComposite_eqToIso η L Q

example {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) :
    pfWhiskerRight (pfWhiskerLeft K η) Q =
      transportEndpoints (comp_assoc K F Q) (comp_assoc K G Q)
        (pfWhiskerLeft K (pfWhiskerRight η Q)) :=
  mixed_eq η K Q

example {F G : B ⥤ᵖ C} (η : F ⟶ G) (K : A ⥤ᵖ B) (Q : C ⥤ᵖ D) :
    mixed η K Q = eqToIso (mixed_eq η K Q) :=
  mixed_eqToIso η K Q

end CategoryTheory.Pseudofunctor.StrongTrans.Tests.WhiskeringEqualityImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportIsoEndpoints_hom_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEqIso_hom_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEqIso_inv_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.iso_eq_eqToIso
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.iso_inv_component
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rightComposite_hom_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rightComposite_inv_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.mixed_hom_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.mixed_inv_app_heq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rightComposite_eq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.rightComposite_eqToIso
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.mixed_eq
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.mixed_eqToIso
