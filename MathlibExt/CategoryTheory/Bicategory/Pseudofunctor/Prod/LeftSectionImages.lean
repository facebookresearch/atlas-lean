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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionImages
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Equivalence.RebaseNaturality

/-!
# The opposite complete fixed-section image

Pairing and the actual strict swap transport the canonical right fixed-section image
comparison to the left fixed section. All object/maps and chosen comparison data remain.
The source and target bicategory universe axes are independent.
-/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor

open Bicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wR vR uR wC vC uC wD vD uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {R : Type uR} [Bicategory.{wR, vR} R]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- The complete canonical right fixed section followed by the product map is its paired image. -/
theorem rightFixedSectionImage_pair_record (G : R ⥤ᵖ C) (r : R) :
    (Bicategory.Prod.sectL A r).toPseudofunctor.comp ((Pseudofunctor.id A).prodMap G) =
      pair (Pseudofunctor.id A) ((Pseudofunctor.constant A r).comp G) :=
  (congrArg (fun P => P.comp ((Pseudofunctor.id A).prodMap G))
    (Pseudofunctor.id_pair_constant (B := A) r).symm).trans
      ((Pseudofunctor.pair_prodMap (Pseudofunctor.id A) (Pseudofunctor.constant A r)
        (Pseudofunctor.id A) G).trans
        (congrArg (fun P => pair P ((Pseudofunctor.constant A r).comp G))
          (Pseudofunctor.id_comp' (Pseudofunctor.id A))))

/-- The opposite complete fixed section retains the actual paired image in the other order. -/
theorem leftFixedSectionImage_pair_record (G : R ⥤ᵖ C) (r : R) :
    (Bicategory.Prod.sectR r A).toPseudofunctor.comp (G.prodMap (Pseudofunctor.id A)) =
      pair ((Pseudofunctor.constant A r).comp G) (Pseudofunctor.id A) :=
  (congrArg (fun P => P.comp (G.prodMap (Pseudofunctor.id A)))
    (Pseudofunctor.constant_pair_id (B := A) r).symm).trans
      ((Pseudofunctor.pair_prodMap (Pseudofunctor.constant A r) (Pseudofunctor.id A)
        G (Pseudofunctor.id A)).trans
        (congrArg (fun P => pair ((Pseudofunctor.constant A r).comp G) P)
          (Pseudofunctor.id_comp' (Pseudofunctor.id A))))

/-- The whole mapped right image through the strict swap is the left image source. -/
theorem leftFixedSectionImage_source_record (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) :
    (((Bicategory.Prod.sectL A r).toPseudofunctor.comp
      ((Pseudofunctor.id A).prodMap G)).comp
      ((Bicategory.Prod.swap A C).toPseudofunctor.comp K)) =
    (((Bicategory.Prod.sectR r A).toPseudofunctor.comp
      (G.prodMap (Pseudofunctor.id A))).comp K) := by
  let I := Pseudofunctor.id A
  let L := (Pseudofunctor.constant A r).comp G
  let S := (Bicategory.Prod.swap A C).toPseudofunctor
  calc
    _ = (pair I L).comp (S.comp K) :=
      congrArg (fun P => P.comp (S.comp K)) (rightFixedSectionImage_pair_record G r)
    _ = ((pair I L).comp S).comp K := (Pseudofunctor.comp_assoc (pair I L) S K).symm
    _ = (pair L I).comp K := congrArg (fun P => P.comp K) (Pseudofunctor.pair_swap I L)
    _ = _ := congrArg (fun P => P.comp K) (leftFixedSectionImage_pair_record G r).symm

/-- Its complete target is the opposite section at the same actual mapped object. -/
theorem leftFixedSectionImage_target_record (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) :
    (Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor.comp
      ((Bicategory.Prod.swap A C).toPseudofunctor.comp K) =
    (Bicategory.Prod.sectR (G.obj r) A).toPseudofunctor.comp K := by
  let I := Pseudofunctor.id A
  let L := Pseudofunctor.constant A (G.obj r)
  let S := (Bicategory.Prod.swap A C).toPseudofunctor
  calc
    _ = (pair I L).comp (S.comp K) :=
      congrArg (fun P => P.comp (S.comp K))
        (Pseudofunctor.id_pair_constant (B := A) (G.obj r)).symm
    _ = ((pair I L).comp S).comp K := (Pseudofunctor.comp_assoc (pair I L) S K).symm
    _ = (pair L I).comp K := congrArg (fun P => P.comp K) (Pseudofunctor.pair_swap I L)
    _ = _ := congrArg (fun P => P.comp K) (Pseudofunctor.constant_pair_id (B := A) (G.obj r))

/-- The original complete fixed-section image equivalence at the left fixed factor. -/
def leftFixedSectionImageMappedEquivalence (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) :
    Bicategory.Equivalence
      (((Bicategory.Prod.sectR r A).toPseudofunctor.comp
        (G.prodMap (Pseudofunctor.id A))).comp K)
      ((Bicategory.Prod.sectR (G.obj r) A).toPseudofunctor.comp K) :=
  Bicategory.Equivalence.rebase (leftFixedSectionImage_source_record G r K).symm
    (leftFixedSectionImage_target_record G r K).symm
    (Pseudofunctor.fixedSectionImageMappedEquivalence G r
      ((Bicategory.Prod.swap A C).toPseudofunctor.comp K))

/-- The source and target rebases preserve the whole original mapped hom component. -/
theorem leftFixedSectionImageMappedEquivalence_hom_app
    (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) (a : A) :
    (leftFixedSectionImageMappedEquivalence G r K).hom.app a =
      (Pseudofunctor.fixedSectionImageMappedEquivalence G r
        ((Bicategory.Prod.swap A C).toPseudofunctor.comp K)).hom.app a := by
  unfold leftFixedSectionImageMappedEquivalence
  apply Pseudofunctor.rebase_hom_app
  exact HEq.rfl

/-- Its original mapId component Iso is retained through the whole strict swap/rebases. -/
def leftFixedSectionImageMappedHomAppIso
    (G : R ⥤ᵖ C) (r : R) (K : (C × A) ⥤ᵖ D) (a : A) :
    (leftFixedSectionImageMappedEquivalence G r K).hom.app a ≅ 𝟙 (K.obj (G.obj r, a)) :=
  eqToIso (leftFixedSectionImageMappedEquivalence_hom_app G r K a) ≪≫
    Pseudofunctor.fixedSectionImageMappedHomAppIso G r
      ((Bicategory.Prod.swap A C).toPseudofunctor.comp K) a

end CategoryTheory.Pseudofunctor
