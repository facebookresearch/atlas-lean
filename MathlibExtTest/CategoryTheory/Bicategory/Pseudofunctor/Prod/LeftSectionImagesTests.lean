/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module
import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.LeftSectionImages

/-!
# Typed interface checks for the left fixed-section images

The canonical right fixed section followed by a product map is the paired image of the
identity with a constant composite, and the opposite fixed section gives the same pair in
the other order. Composing with the strict swap identifies the mapped right image with the
left one on both source and target, which rebases the mapped fixed-section image
equivalence to the left fixed factor; the rebase keeps the original hom component and its
identity comparison isomorphism.
-/

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wR vR uR wC vC uC wD vD uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {R : Type uR} [Bicategory.{wR, vR} R]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- The right fixed section followed by the product map is its paired image. -/
example (G : R ⥤ᵖ C) (r : R) :
    (Bicategory.Prod.sectL A r).toPseudofunctor.comp ((Pseudofunctor.id A).prodMap G) =
      pair (Pseudofunctor.id A) ((Pseudofunctor.constant A r).comp G) :=
  rightFixedSectionImage_pair_record G r

/-- The left fixed section gives the paired image in the other order. -/
example (G : R ⥤ᵖ C) (r : R) :
    (Bicategory.Prod.sectR r A).toPseudofunctor.comp (G.prodMap (Pseudofunctor.id A)) =
      pair ((Pseudofunctor.constant A r).comp G) (Pseudofunctor.id A) :=
  leftFixedSectionImage_pair_record G r

/-- The mapped right image through the strict swap is the left image source. -/
example (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) :
    (((Bicategory.Prod.sectL A r).toPseudofunctor.comp
      ((Pseudofunctor.id A).prodMap G)).comp
      ((Bicategory.Prod.swap A C).toPseudofunctor.comp K)) =
    (((Bicategory.Prod.sectR r A).toPseudofunctor.comp
      (G.prodMap (Pseudofunctor.id A))).comp K) :=
  leftFixedSectionImage_source_record G r K

/-- Its target is the opposite section at the mapped object. -/
example (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) :
    (Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor.comp
      ((Bicategory.Prod.swap A C).toPseudofunctor.comp K) =
    (Bicategory.Prod.sectR (G.obj r) A).toPseudofunctor.comp K :=
  leftFixedSectionImage_target_record G r K

/-- The rebased mapped fixed-section image equivalence at the left fixed factor. -/
example (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) :
    Bicategory.Equivalence
      (((Bicategory.Prod.sectR r A).toPseudofunctor.comp
        (G.prodMap (Pseudofunctor.id A))).comp K)
      ((Bicategory.Prod.sectR (G.obj r) A).toPseudofunctor.comp K) :=
  leftFixedSectionImageMappedEquivalence G r K

/-- The rebases preserve the original mapped hom component. -/
example (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) (a : A) :
    (leftFixedSectionImageMappedEquivalence G r K).hom.app a =
      (Pseudofunctor.fixedSectionImageMappedEquivalence G r
        ((Bicategory.Prod.swap A C).toPseudofunctor.comp K)).hom.app a :=
  leftFixedSectionImageMappedEquivalence_hom_app G r K a

/-- The mapId component isomorphism is retained through the swap and rebases. -/
example (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) (a : A) :
    (leftFixedSectionImageMappedEquivalence G r K).hom.app a ≅ 𝟙 (K.obj (G.obj r, a)) :=
  leftFixedSectionImageMappedHomAppIso G r K a

end CategoryTheory.Pseudofunctor
