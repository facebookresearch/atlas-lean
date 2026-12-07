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

public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.UnitSections
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Prod.Coherence
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.Constant
public import MathlibExt.CategoryTheory.Bicategory.Pseudofunctor.PairEquivalence

/-! Whole fixed-factor images reuse the canonical constant-image equivalence. -/

@[expose] public section

noncomputable section

namespace CategoryTheory.Pseudofunctor

open CategoryTheory Category Bicategory Pseudofunctor Gurski.UnitBicategory
open scoped Pseudofunctor.StrongTrans

universe wA vA uA wR vR uR wC vC uC wD vD uD

variable {A : Type uA} [Bicategory.{wA, vA} A]
  {R : Type uR} [Bicategory.{wR, vR} R]
  {C : Type uC} [Bicategory.{wC, vC} C]
  {D : Type uD} [Bicategory.{wD, vD} D]

/-- The whole fixed-factor image is the same existing normal-unit product route. -/
theorem fixedSectionImageSourceBoundary (G : R ⥤ᵖ C) (r : R) :
    (Bicategory.Prod.sectL A star).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap ((normalFunctor r).comp G)) =
      (Bicategory.Prod.sectL A r).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap G) := by
  let N := normalFunctor r
  let S := (Bicategory.Prod.sectL A star).toPseudofunctor
  let Q := (Pseudofunctor.id A).prodMap N
  let K := (Pseudofunctor.id A).prodMap G
  have hFactor : Q.comp K =
      (Pseudofunctor.id A).prodMap (N.comp G) := by
    exact (Pseudofunctor.prodMap_comp (Pseudofunctor.id A) (Pseudofunctor.id A) N G).trans
      (congrArg (fun F => F.prodMap (N.comp G))
        (Pseudofunctor.id_comp' (Pseudofunctor.id A)))
  exact (congrArg (fun F => S.comp F) hFactor.symm).trans
    ((Pseudofunctor.comp_assoc S Q K).symm.trans
      (congrArg (fun F => F.comp K) (normalFunctor_sectL (D := A) r)))

/-- The canonical constant-image equivalence paired with the identity, rebased to the complete
fixed-section endpoints. -/
def fixedSectionImageEquivalence (G : R ⥤ᵖ C) (r : R) :
    Bicategory.Equivalence
      ((Bicategory.Prod.sectL A r).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap G))
      (Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor := by
  let E := Pseudofunctor.pairEquivalence
    (Bicategory.Equivalence.id (Pseudofunctor.id A))
    (Pseudofunctor.constantImageEquivalence (B := A) G r)
  have hSource :
      (Bicategory.Prod.sectL A r).toPseudofunctor.comp
          ((Pseudofunctor.id A).prodMap G) =
        Pseudofunctor.pair (Pseudofunctor.id A) ((Pseudofunctor.constant A r).comp G) :=
    (congrArg (fun F => F.comp ((Pseudofunctor.id A).prodMap G))
      (Pseudofunctor.id_pair_constant (B := A) r).symm).trans
      ((Pseudofunctor.pair_prodMap (Pseudofunctor.id A) (Pseudofunctor.constant A r)
        (Pseudofunctor.id A) G).trans
        (congrArg (fun F => Pseudofunctor.pair F ((Pseudofunctor.constant A r).comp G))
          (Pseudofunctor.id_comp' (Pseudofunctor.id A))))
  exact Bicategory.Equivalence.rebase
    hSource (Pseudofunctor.id_pair_constant (B := A) (G.obj r)).symm E

/-- The full comparison has the identity at the actual fixed image object. -/
theorem fixedSectionImageEquivalence_hom_app (G : R ⥤ᵖ C) (r : R) (a : A) :
    (fixedSectionImageEquivalence (A := A) G r).hom.app a = (𝟙 a, 𝟙 (G.obj r)) := by
  have hConstant : (Pseudofunctor.constantImageEquivalence (B := A) G r).hom.app a =
      𝟙 (G.obj r) := by
    unfold Pseudofunctor.constantImageEquivalence
    apply Pseudofunctor.rebase_hom_app
    exact HEq.rfl
  have hPair : (Pseudofunctor.pairEquivalence
      (Bicategory.Equivalence.id (Pseudofunctor.id A))
      (Pseudofunctor.constantImageEquivalence (B := A) G r)).hom.app a =
      (𝟙 a, (Pseudofunctor.constantImageEquivalence (B := A) G r).hom.app a) := by
    unfold Pseudofunctor.pairEquivalence
    apply Pseudofunctor.rebase_hom_app
    exact HEq.rfl
  unfold fixedSectionImageEquivalence
  apply Pseudofunctor.rebase_hom_app
  exact (heq_of_eq (hPair.trans (congrArg (fun z => (𝟙 a, z)) hConstant))).symm

/-- Map the same whole fixed-factor comparison through an arbitrary product pseudofunctor. -/
def fixedSectionImageMappedEquivalence (G : R ⥤ᵖ C) (r : R) (K : (A × C) ⥤ᵖ D) :
    Bicategory.Equivalence
      (((Bicategory.Prod.sectL A r).toPseudofunctor.comp
        ((Pseudofunctor.id A).prodMap G)).comp K)
      ((Bicategory.Prod.sectL A (G.obj r)).toPseudofunctor.comp K) :=
  Pseudofunctor.equivPfWhiskerRight K (fixedSectionImageEquivalence (A := A) G r)

/-- The mapped comparison retains the actual product map on its identity pair. -/
theorem fixedSectionImageMappedEquivalence_hom_app
    (G : R ⥤ᵖ C) (r : R) (K : (A × C) ⥤ᵖ D) (a : A) :
    (fixedSectionImageMappedEquivalence G r K).hom.app a =
      K.map (X := (a, G.obj r)) (Y := (a, G.obj r)) (𝟙 a, 𝟙 (G.obj r)) := by
  change K.map ((fixedSectionImageEquivalence (A := A) G r).hom.app a) = _
  rw [fixedSectionImageEquivalence_hom_app]
  rfl

/-- Its point comparison uses the actual product pseudofunctor mapId cap. -/
def fixedSectionImageMappedHomAppIso
    (G : R ⥤ᵖ C) (r : R) (K : (A × C) ⥤ᵖ D) (a : A) :
    (fixedSectionImageMappedEquivalence G r K).hom.app a ≅ 𝟙 (K.obj (a, G.obj r)) :=
  eqToIso (fixedSectionImageMappedEquivalence_hom_app G r K a) ≪≫ K.mapId (a, G.obj r)

end CategoryTheory.Pseudofunctor

end
