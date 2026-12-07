/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.MappedSections

/-!
# Ordinary clients of full mapped section and triple-boundary comparisons

The four weak bicategories retain all independent universe triples. Both mapped
section Isos, both whole triple endpoint equalities and both entire triple-action
Isos are retained with the original product records and endpoint transports.
-/

noncomputable section

namespace CategoryTheory.Pseudofunctor.MappedSections.Tests.ImportIntegrity

open Category Bicategory Pseudofunctor
open scoped Pseudofunctor.StrongTrans

universe uA vA wA uB vB wB uC vC wC uD vD wD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {B : Type uB} [Bicategory.{wB, vB} B]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

example (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
        ((Pseudofunctor.id A).prodMap K) ≅
      StrongTrans.transportEndpoints (Pseudofunctor.sectR_comp_prodMap p K)
        (Pseudofunctor.sectR_comp_prodMap q K)
        (pfWhiskerLeft K (Bicategory.Prod.sectRStrongTrans (C := C) m)) :=
  sectRMapIso K m

example (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
        (K.prodMap (Pseudofunctor.id A)) ≅
      StrongTrans.transportEndpoints (Pseudofunctor.sectL_comp_prodMap K p)
        (Pseudofunctor.sectL_comp_prodMap K q)
        (pfWhiskerLeft K (Bicategory.Prod.sectLStrongTrans (B := C) m)) :=
  sectLMapIso K m

example (K : B ⥤ᵖ C) (J : (A × C) ⥤ᵖ D) (p : A) :
    K.comp ((Bicategory.Prod.sectR p C).toPseudofunctor.comp J) =
      (Bicategory.Prod.sectR p B).toPseudofunctor.comp
        (((Pseudofunctor.id A).prodMap K).comp J) :=
  sectRTripleBoundary K J p

example (K : B ⥤ᵖ C) (J : (C × A) ⥤ᵖ D) (p : A) :
    K.comp ((Bicategory.Prod.sectL C p).toPseudofunctor.comp J) =
      (Bicategory.Prod.sectL B p).toPseudofunctor.comp
        ((K.prodMap (Pseudofunctor.id A)).comp J) :=
  sectLTripleBoundary K J p

example (K : B ⥤ᵖ C) (J : (A × C) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    StrongTrans.transportEndpoints (sectRTripleBoundary K J p)
        (sectRTripleBoundary K J q)
        (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
          (((Pseudofunctor.id A).prodMap K).comp J)) ≅
      pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := C) m) J) :=
  sectRTripleIso K J m

example (K : B ⥤ᵖ C) (J : (C × A) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    StrongTrans.transportEndpoints (sectLTripleBoundary K J p)
        (sectLTripleBoundary K J q)
        (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
          ((K.prodMap (Pseudofunctor.id A)).comp J)) ≅
      pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := C) m) J) :=
  sectLTripleIso K J m

example (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    (sectRMapIso K m).hom ≫ (sectRMapIso K m).inv =
      𝟙 (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
        ((Pseudofunctor.id A).prodMap K)) :=
  (sectRMapIso K m).hom_inv_id

example (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    (sectRMapIso K m).inv ≫ (sectRMapIso K m).hom =
      𝟙 (StrongTrans.transportEndpoints (Pseudofunctor.sectR_comp_prodMap p K)
        (Pseudofunctor.sectR_comp_prodMap q K)
        (pfWhiskerLeft K (Bicategory.Prod.sectRStrongTrans (C := C) m))) :=
  (sectRMapIso K m).inv_hom_id

example (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    (sectLMapIso K m).hom ≫ (sectLMapIso K m).inv =
      𝟙 (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
        (K.prodMap (Pseudofunctor.id A))) :=
  (sectLMapIso K m).hom_inv_id

example (K : B ⥤ᵖ C) {p q : A} (m : p ⟶ q) :
    (sectLMapIso K m).inv ≫ (sectLMapIso K m).hom =
      𝟙 (StrongTrans.transportEndpoints (Pseudofunctor.sectL_comp_prodMap K p)
        (Pseudofunctor.sectL_comp_prodMap K q)
        (pfWhiskerLeft K (Bicategory.Prod.sectLStrongTrans (B := C) m))) :=
  (sectLMapIso K m).inv_hom_id

example (K : B ⥤ᵖ C) (J : (A × C) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    (sectRTripleIso K J m).hom ≫ (sectRTripleIso K J m).inv =
      𝟙 (StrongTrans.transportEndpoints (sectRTripleBoundary K J p)
        (sectRTripleBoundary K J q)
        (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := B) m)
          (((Pseudofunctor.id A).prodMap K).comp J))) :=
  (sectRTripleIso K J m).hom_inv_id

example (K : B ⥤ᵖ C) (J : (A × C) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    (sectRTripleIso K J m).inv ≫ (sectRTripleIso K J m).hom =
      𝟙 (pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectRStrongTrans (C := C) m) J)) :=
  (sectRTripleIso K J m).inv_hom_id

example (K : B ⥤ᵖ C) (J : (C × A) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    (sectLTripleIso K J m).hom ≫ (sectLTripleIso K J m).inv =
      𝟙 (StrongTrans.transportEndpoints (sectLTripleBoundary K J p)
        (sectLTripleBoundary K J q)
        (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := B) m)
          ((K.prodMap (Pseudofunctor.id A)).comp J))) :=
  (sectLTripleIso K J m).hom_inv_id

example (K : B ⥤ᵖ C) (J : (C × A) ⥤ᵖ D) {p q : A} (m : p ⟶ q) :
    (sectLTripleIso K J m).inv ≫ (sectLTripleIso K J m).hom =
      𝟙 (pfWhiskerLeft K (pfWhiskerRight (Bicategory.Prod.sectLStrongTrans (B := C) m) J)) :=
  (sectLTripleIso K J m).inv_hom_id

end CategoryTheory.Pseudofunctor.MappedSections.Tests.ImportIntegrity

#print axioms CategoryTheory.Pseudofunctor.MappedSections.sectRMapIso
#print axioms CategoryTheory.Pseudofunctor.MappedSections.sectLMapIso
#print axioms CategoryTheory.Pseudofunctor.MappedSections.sectRTripleBoundary
#print axioms CategoryTheory.Pseudofunctor.MappedSections.sectLTripleBoundary
#print axioms CategoryTheory.Pseudofunctor.MappedSections.sectRTripleIso
#print axioms CategoryTheory.Pseudofunctor.MappedSections.sectLTripleIso
