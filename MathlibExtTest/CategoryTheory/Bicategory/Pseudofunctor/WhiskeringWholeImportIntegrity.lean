/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.WhiskeringWholeComparison

/-!
# Ordinary clients of whole native whiskering and endpoint comparison

All four bicategories are arbitrary and retain independent universe triples.
Both directions and both inverse caps of the original modification Iso are tested.
Endpoint equations compare complete strong transformations, not only their components.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.Tests.WhiskeringWholeImportIntegrity

open Category Bicategory
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H} (e : η ≅ θ) :
    (pfWhiskerLeftIso F e).hom = pfWhiskerLeftMod F e.hom := rfl

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H} (e : η ≅ θ) :
    (pfWhiskerLeftIso F e).inv = pfWhiskerLeftMod F e.inv := rfl

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H} (e : η ≅ θ) :
    (pfWhiskerLeftIso F e).hom ≫ (pfWhiskerLeftIso F e).inv = 𝟙 (pfWhiskerLeft F η) :=
  (pfWhiskerLeftIso F e).hom_inv_id

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H} (e : η ≅ θ) :
    (pfWhiskerLeftIso F e).inv ≫ (pfWhiskerLeftIso F e).hom = 𝟙 (pfWhiskerLeft F θ) :=
  (pfWhiskerLeftIso F e).inv_hom_id

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} {η θ : G ⟶ H} (e : η ≅ θ) :
    (StrongTrans.leftWhiskeringFunctor F G H).mapIso e = pfWhiskerLeftIso F e :=
  leftWhiskeringFunctor_mapIso F e

example (F : A ⥤ᵖ B) {G H : B ⥤ᵖ C} (η : G ⟶ H) (Q : C ⥤ᵖ D) :
    HEq (pfWhiskerRight (pfWhiskerLeft F η) Q) (pfWhiskerLeft F (pfWhiskerRight η Q)) :=
  pfWhiskerLeft_pfWhiskerRight F η Q

example {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G')
    (η : F' ⟶ G') (Q : B ⥤ᵖ C) :
    pfWhiskerRight (StrongTrans.transportEndpoints hF hG η) Q =
      StrongTrans.transportEndpoints
        (congrArg (fun K => K.comp Q) hF) (congrArg (fun K => K.comp Q) hG)
        (pfWhiskerRight η Q) :=
  StrongTrans.transportEndpoints_pfWhiskerRight hF hG η Q

example (K : A ⥤ᵖ B) {F F' G G' : B ⥤ᵖ C}
    (hF : F = F') (hG : G = G') (η : F' ⟶ G') :
    pfWhiskerLeft K (StrongTrans.transportEndpoints hF hG η) =
      StrongTrans.transportEndpoints
        (congrArg (fun L => K.comp L) hF) (congrArg (fun L => K.comp L) hG)
        (pfWhiskerLeft K η) :=
  StrongTrans.transportEndpoints_pfWhiskerLeft K hF hG η

example {F F' G G' : A ⥤ᵖ B} (hF : F = F') (hG : G = G') (h : F' = G') :
    StrongTrans.transportEndpoints hF hG (equalityStrong h) =
      equalityStrong (hF.trans (h.trans hG.symm)) :=
  transportEndpoints_equalityStrong hF hG h

example (K : A ⥤ᵖ B) {F G : B ⥤ᵖ C} (h : F = G) :
    pfWhiskerLeft K (equalityStrong h) = equalityStrong (congrArg (fun L => K.comp L) h) :=
  pfWhiskerLeft_equalityStrong K h

end CategoryTheory.Pseudofunctor.Tests.WhiskeringWholeImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.pfWhiskerLeftIso
#print axioms CategoryTheory.Pseudofunctor.leftWhiskeringFunctor_mapIso
#print axioms CategoryTheory.Pseudofunctor.pfWhiskerLeft_pfWhiskerRight
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_pfWhiskerLeft
#print axioms CategoryTheory.Pseudofunctor.transportEndpoints_equalityStrong
#print axioms CategoryTheory.Pseudofunctor.pfWhiskerLeft_equalityStrong
#print axioms CategoryTheory.Pseudofunctor.StrongTrans.transportEndpoints_pfWhiskerRight
