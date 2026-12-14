/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntCoefficientFamilyReindexing
public import MathlibExt.Algebra.Homology.CartanEilenberg.IntInfinityGradedObstruction
public import MathlibExt.Algebra.Homology.ResolutionProductTailZeroEdge
public import Mathlib.CategoryTheory.ComposableArrows.Basic
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Finite-column coefficient families and the zero-column edge

A coefficient diagram with an upper bound on its mapped resolution columns
has a natural grade-to-infinity isomorphism. The original product-total
homology maps through this grade and genuine infinity to the native second
page. Exact target functors transport the diagram and its infinity-grade
short exact sequences; additive target functors retain the same column bound.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits CategoryTheory.SpectralSequence
open HomologicalComplex HomologicalComplex₂
open HomologicalComplex₂.ResolutionProductTailCommonBoundary
open HomologicalComplex₂.ResolutionProductTailCoefficient

universe uC vC uD vD uJ vJ uE vE

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {J : Type uJ} [Category.{vJ} J]
  {A : CochainComplex C ℤ} (Q : InjectiveCartanEilenbergResolutionInt A)
  (Φ : J ⥤ (coefficientModels Q (D := D)).FullSubcategory)

local notation "F" j => (Φ.obj j).obj.obj
local notation "M" j => (F j).op.mapBicomplexInt Q.bicomplex

local instance (j : J) : (M j).HasTotal (.down ℤ) := (Φ.obj j).property

/-- The original product-total cohomology is a coefficient diagram. -/
def coefficientTotalHomologyFamily (q : ℤ) : J ⥤ D where
  obj j := (M j).dualResolutionTotal.homology q
  map f := homologyMap (totalMap Q.bicomplex (Φ.map f).hom.hom) q
  map_id j := by
    simp only [Functor.map_id, ObjectProperty.FullSubcategory.id_hom, totalMap,
      bicomplexMap, NatTrans.op_id, NatTrans.mapHomologicalComplex_id, NatTrans.id_app,
      oppositeTotalMap_id, homologyMap_id]
  map_comp f g := by
    simp only [Functor.map_comp, ObjectProperty.FullSubcategory.comp_hom, totalMap,
      bicomplexMap, NatTrans.op_comp, NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
      oppositeTotalMap_comp, homologyMap_comp]

/-- The second-page diagram uses the whole coefficient spectral-sequence functor. -/
def coefficientSecondPageFamily (q : ℤ) : J ⥤ D :=
  Φ ⋙ Q.secondPageCoefficientFunctor 0 q

variable [LocallySmall.{vD} D] [WellPowered.{vD} D]
  [HasWidePullbacks.{vD} D] [HasCoproducts.{vD} D]

/-- The genuine initial infinity quotients retain the native coefficient maps. -/
def coefficientInfinityFamily (q : ℤ) : J ⥤ D where
  obj j := initialPageInfinity (M j).dualResolutionTailSpectralSequence (0, q)
  map f := initialPageInfinityMap (Q.coefficientSpectralSequenceFunctor.map (Φ.map f)) (0, q)
  map_id j := by simp only [Functor.map_id, initialPageInfinityMap_id]
  map_comp f g := by simp only [Functor.map_comp, initialPageInfinityMap_comp]

/-- Genuine infinity maps naturally to the original second page at the zero column. -/
def coefficientInfinityToSecondPage (q : ℤ) :
    Q.coefficientInfinityFamily Φ q ⟶ Q.coefficientSecondPageFamily Φ q where
  app j := initialInfinityEdge (M j).dualResolutionTailSpectralSequence (0, q) 1
    (zeroColumnInfinityBoundaries_isZero (M j) (Q.secondFamilyMappedNegativeSupport (F j)) q)
  naturality j k f := by
    simpa only [coefficientInfinityFamily, coefficientSecondPageFamily,
      secondPageCoefficientFunctor] using
      initialInfinityEdge_naturality (Q.coefficientSpectralSequenceFunctor.map (Φ.map f))
        (0, q) 1
        (zeroColumnInfinityBoundaries_isZero (M j) (Q.secondFamilyMappedNegativeSupport (F j)) q)
        (zeroColumnInfinityBoundaries_isZero (M k) (Q.secondFamilyMappedNegativeSupport (F k)) q)

variable [HasCountableProducts D]
  (b : ℤ) (hupper : ∀ j (i r : ℤ), b ≤ r → IsZero (((M j).X i).X r))

/-- The mapped-column bound earns the infinity-to-grade isomorphism at every coefficient vertex. -/
def coefficientFiniteColumnGradeIso (q : ℤ) (j : J) :
    (Q.coefficientInfinityFamily Φ q).obj j ≅ grade (M j) 0 q := by
  simpa only [zero_add] using
    Q.secondFamilyInfinityGradeIsoOfFiniteColumns (F j) b (hupper j) 0 q

/-- The finite-column inverse is the original coefficient grade-to-infinity map. -/
@[simp]
theorem coefficientFiniteColumnGradeIso_inv (q : ℤ) (j : J) :
    (Q.coefficientFiniteColumnGradeIso Φ b hupper q j).inv =
      gradeToInfinity (F := F j) Q.bicomplex Q.vanishes 0 q := by
  simpa only [coefficientFiniteColumnGradeIso, zero_add] using
    Q.secondFamilyInfinityGradeIsoOfFiniteColumns_inv (F j) b (hupper j) 0 q

/-- The physical image grades form a diagram through their earned infinity comparison. -/
def coefficientGradeFamily (q : ℤ) : J ⥤ D where
  obj j := grade (M j) 0 q
  map {j k} f := (Q.coefficientFiniteColumnGradeIso Φ b hupper q j).inv ≫
    (Q.coefficientInfinityFamily Φ q).map f ≫
      (Q.coefficientFiniteColumnGradeIso Φ b hupper q k).hom
  map_id j := by simp only [Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  map_comp f g := by
    simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]

/-- Transport through infinity recovers the original coefficient map on the physical grade. -/
@[simp]
theorem coefficientGradeFamily_map (q : ℤ) {j k : J} (f : j ⟶ k) :
    (Q.coefficientGradeFamily Φ b hupper q).map f =
      gradeMap Q.bicomplex (Φ.map f).hom.hom 0 q := by
  apply (cancel_mono (Q.coefficientFiniteColumnGradeIso Φ b hupper q k).inv).1
  simp only [coefficientGradeFamily, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]
  simpa only [coefficientFiniteColumnGradeIso_inv, coefficientInfinityFamily,
    coefficientSpectralSequenceFunctor, infinityMap, zero_add] using
      (gradeToInfinity_naturality Q.bicomplex (Φ.map f).hom.hom Q.vanishes 0 q).symm

/-- The finite-column comparison is a natural isomorphism of entire coefficient diagrams. -/
def coefficientGradeInfinityIso (q : ℤ) :
    Q.coefficientGradeFamily Φ b hupper q ≅ Q.coefficientInfinityFamily Φ q :=
  NatIso.ofComponents (fun j => (Q.coefficientFiniteColumnGradeIso Φ b hupper q j).symm)
    (fun f => by
      simp only [coefficientGradeFamily, Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id])

/-- The family comparison retains the same original grade-to-infinity arrow. -/
@[simp]
theorem coefficientGradeInfinityIso_hom_app (q : ℤ) (j : J) :
    (Q.coefficientGradeInfinityIso Φ b hupper q).hom.app j =
      gradeToInfinity (F := F j) Q.bicomplex Q.vanishes 0 q := by
  change (Q.coefficientFiniteColumnGradeIso Φ b hupper q j).inv = _
  exact coefficientFiniteColumnGradeIso_inv Q Φ b hupper q j

/-- Original total cohomology maps naturally to its zero-column image grade. -/
def coefficientTotalToGrade (q : ℤ) :
    Q.coefficientTotalHomologyFamily Φ q ⟶ Q.coefficientGradeFamily Φ b hupper q where
  app j := totalToZeroGrade (M j) (Q.secondFamilyMappedNegativeSupport (F j)) q
  naturality j k f := by
    simpa only [coefficientTotalHomologyFamily, coefficientGradeFamily_map] using
      totalToZeroGrade_naturality Q.bicomplex Q.vanishes (Φ.map f).hom.hom q

/-- The three arrows retain original total homology, physical grade, genuine infinity and E₂. -/
def finiteColumnCoefficientFamilyDiagram (q : ℤ) : ComposableArrows (J ⥤ D) 3 :=
  ComposableArrows.mk₃ (Q.coefficientTotalToGrade Φ b hupper q)
    (Q.coefficientGradeInfinityIso Φ b hupper q).hom
      (Q.coefficientInfinityToSecondPage Φ q)

/-- The terminal arrow is the original zero-column total-cohomology edge at each vertex. -/
theorem finiteColumnCoefficientFamilyDiagram_hom_app (q : ℤ) (j : J) :
    (Q.finiteColumnCoefficientFamilyDiagram Φ b hupper q).hom.app j =
      zeroColumnTotalEdge (F := F j) Q.bicomplex Q.vanishes q := by
  change (Q.coefficientTotalToGrade Φ b hupper q).app j ≫
      (Q.coefficientGradeInfinityIso Φ b hupper q).hom.app j ≫
        (Q.coefficientInfinityToSecondPage Φ q).app j = _
  simp only [coefficientTotalToGrade, coefficientGradeInfinityIso_hom_app,
    coefficientInfinityToSecondPage, zeroColumnTotalEdge, zero_add]

variable {E : Type uE} [Category.{vE} E] [Abelian E]

/-- A target functor transports the same four coefficient diagrams and their original arrows. -/
def finiteColumnCoefficientFamilyDiagramTarget (H : D ⥤ E) (q : ℤ) :
    ComposableArrows (J ⥤ E) 3 :=
  (((Functor.whiskeringRight J D E).obj H).mapComposableArrows 3).obj
    (Q.finiteColumnCoefficientFamilyDiagram Φ b hupper q)

/-- The transported terminal edge uses the target functor's actual map on the original edge. -/
theorem finiteColumnCoefficientFamilyDiagramTarget_hom_app (H : D ⥤ E) (q : ℤ) (j : J) :
    (Q.finiteColumnCoefficientFamilyDiagramTarget Φ b hupper H q).hom.app j =
      H.map (zeroColumnTotalEdge (F := F j) Q.bicomplex Q.vanishes q) := by
  change H.map ((Q.finiteColumnCoefficientFamilyDiagram Φ b hupper q).hom.app j) = _
  rw [finiteColumnCoefficientFamilyDiagram_hom_app]

include hupper in
/-- Additive target postcomposition preserves the same bound on the actual mapped cells. -/
theorem coefficientMappedUpperSupport_postcompose (H : D ⥤ E) [H.Additive] :
    ∀ j (i r : ℤ), b ≤ r →
      IsZero ((((F j ⋙ H).op.mapBicomplexInt Q.bicomplex).X i).X r) := by
  intro j i r hr
  change IsZero (H.op.obj (((M j).X i).X r))
  exact H.op.map_isZero (hupper j i r hr)

/-- Exact target transport preserves the original infinity-grade short exact sequence. -/
theorem secondFamilyInfinityGradeSequence_map_exact (H : D ⥤ E)
    [H.Additive] [PreservesFiniteLimits H] [PreservesFiniteColimits H]
    (j : J) (p q : ℤ) :
    ((Q.secondFamilyInfinityGradeSequence (F j) p q).map H).ShortExact :=
  (Q.secondFamilyInfinityGradeSequence_shortExact (F j) p q).map_of_exact H

/-- The middle finite-column arrow remains invertible under actual target transport. -/
theorem coefficientGradeInfinityIso_target_isIso (H : D ⥤ E) (q : ℤ) :
    IsIso (Functor.whiskerRight (Q.coefficientGradeInfinityIso Φ b hupper q).hom H) := by
  infer_instance

end CochainComplex.InjectiveCartanEilenbergResolutionInt
