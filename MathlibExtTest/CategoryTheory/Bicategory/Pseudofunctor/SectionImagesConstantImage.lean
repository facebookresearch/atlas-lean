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

import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.SectionImages

/-!
# Canonical constant-image data for fixed sections

Read back the paired canonical equivalence at the complete section endpoints,
including its chosen inverse, unit, counit, and mapped comparison caps.
-/

noncomputable section

namespace CategoryTheory

open Category Bicategory Pseudofunctor Gurski.UnitBicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wR vR uR wC vC uC wD vD uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {R : Type uR} [Bicategory.{wR, vR} R]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

example (r : R) : normalFunctor r = Pseudofunctor.constant Carrier r := rfl

example (G : R ⥤ᵖ C) (r : R) :
    (Bicategory.Prod.sectL A star).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap ((normalFunctor r).comp G)) =
      (Bicategory.Prod.sectL A r).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap G) :=
  fixedSectionImageSourceBoundary G r

example (G : R ⥤ᵖ C) (r : R) :
    HEq (fixedSectionImageEquivalence (A := A) G r).hom
      (pairEquivalence (Bicategory.Equivalence.id (Pseudofunctor.id A))
        (constantImageEquivalence (B := A) G r)).hom := by
  unfold fixedSectionImageEquivalence
  exact Bicategory.Equivalence.rebase_hom _ _ _

example (G : R ⥤ᵖ C) (r : R) :
    HEq (fixedSectionImageEquivalence (A := A) G r).inv
      (pairEquivalence (Bicategory.Equivalence.id (Pseudofunctor.id A))
        (constantImageEquivalence (B := A) G r)).inv := by
  unfold fixedSectionImageEquivalence
  exact Bicategory.Equivalence.rebase_inv _ _ _

example (G : R ⥤ᵖ C) (r : R) :
    HEq (fixedSectionImageEquivalence (A := A) G r).unit
      (pairEquivalence (Bicategory.Equivalence.id (Pseudofunctor.id A))
        (constantImageEquivalence (B := A) G r)).unit := by
  unfold fixedSectionImageEquivalence
  exact Bicategory.Equivalence.rebase_unit _ _ _

example (G : R ⥤ᵖ C) (r : R) :
    HEq (fixedSectionImageEquivalence (A := A) G r).counit
      (pairEquivalence (Bicategory.Equivalence.id (Pseudofunctor.id A))
        (constantImageEquivalence (B := A) G r)).counit := by
  unfold fixedSectionImageEquivalence
  exact Bicategory.Equivalence.rebase_counit _ _ _

example (G : R ⥤ᵖ C) (r : R) (a : A) :
    (fixedSectionImageEquivalence G r).hom.app a = (𝟙 a, 𝟙 (G.obj r)) :=
  fixedSectionImageEquivalence_hom_app G r a

example (G : R ⥤ᵖ C) (r : R) {a b : A} {s t : a ⟶ b} (η : s ⟶ t) :
    let P := (Bicategory.Prod.sectL A r).toPseudofunctor.comp
      ((Pseudofunctor.id A).prodMap G)
    let Q := (Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor
    let E := fixedSectionImageEquivalence (A := A) G r
    P.map₂ η ▷ E.hom.app b ≫ (E.hom.naturality t).hom =
      (E.hom.naturality s).hom ≫ E.hom.app a ◁ Q.map₂ η :=
  (fixedSectionImageEquivalence G r).hom.naturality_naturality η

example (G : R ⥤ᵖ C) (r : R) {a b : A} {s t : a ⟶ b} (η : s ⟶ t) :
    let P := (Bicategory.Prod.sectL A r).toPseudofunctor.comp
      ((Pseudofunctor.id A).prodMap G)
    let Q := (Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor
    let E := fixedSectionImageEquivalence (A := A) G r
    Q.map₂ η ▷ E.inv.app b ≫ (E.inv.naturality t).hom =
      (E.inv.naturality s).hom ≫ E.inv.app a ◁ P.map₂ η :=
  (fixedSectionImageEquivalence G r).inv.naturality_naturality η

example (G : R ⥤ᵖ C) (r : R) (K : (A × C) ⥤ᵖ D) (a : A) :
    fixedSectionImageMappedHomAppIso G r K a =
      eqToIso (fixedSectionImageMappedEquivalence_hom_app G r K a) ≪≫
        K.mapId (a, G.obj r) := rfl

example (G : R ⥤ᵖ C) (r : R) (K : (A × C) ⥤ᵖ D) :
    let P := (Bicategory.Prod.sectL A r).toPseudofunctor.comp
      ((Pseudofunctor.id A).prodMap G)
    let E := fixedSectionImageEquivalence (A := A) G r
    (fixedSectionImageMappedEquivalence G r K).unit =
      (pfWhiskerRightOne P K).symm ≪≫ pfWhiskerRightIso K E.unit ≪≫
        pfWhiskerRightVcomp E.hom E.inv K := rfl

example (G : R ⥤ᵖ C) (r : R) (K : (A × C) ⥤ᵖ D) :
    let Q := (Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor
    let E := fixedSectionImageEquivalence (A := A) G r
    (fixedSectionImageMappedEquivalence G r K).counit =
      (pfWhiskerRightVcomp E.inv E.hom K).symm ≪≫ pfWhiskerRightIso K E.counit ≪≫
        pfWhiskerRightOne Q K := rfl

end CategoryTheory
