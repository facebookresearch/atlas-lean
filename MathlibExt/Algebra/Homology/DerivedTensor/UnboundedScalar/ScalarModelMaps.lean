/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.DerivedModelFactory

/-!
# Actual arbitrary-unbounded scalar model maps and model independence

The native unique source K-projective homotopy lift of a derived input map gives its
actual mapped model morphism. Identity, composition and source-model independence
follow from that lift's augmentation characterization. These maps require actual
source K-projective/QI data, not a desired scalar comparison or scalar-flatness law.

Every additive coefficient functor can use these maps. For scalar extension the mapped
complexes additionally retain genuine K-projectivity by the exact restriction adjunction.
The full-derived factory computes by any actual source model, with a natural comparison
to its initially selected family; no additional comparison coherence is input data.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u uD vD

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R] [HasDerivedCategory (ModuleCat.{u} R)]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : ModuleCat.{u} R ⥤ D) [F.Additive]

/-- The actual mapped source lift of a derived input map, expressed on the mapped cochain models. -/
def sourceModelMappedMap {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj p.complex) ⟶
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj q.complex) :=
  (modelHomotopyValueObjIso F p.complex).inv ≫
    (modelHomotopyValue F).map (p.derivedLift q h) ≫
    (modelHomotopyValueObjIso F q.complex).hom

/-- Actual mapped model maps compose because their native source homotopy lifts compose. -/
theorem sourceModelMappedMap_comp {X Y Z : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y) (r : SourceModel Z)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y)
    (k : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj Z) :
    sourceModelMappedMap F p r (h ≫ k) =
      sourceModelMappedMap F p q h ≫ sourceModelMappedMap F q r k := by
  simp only [sourceModelMappedMap, SourceModel.derivedLift_comp, Functor.map_comp,
    Category.assoc, Iso.hom_inv_id_assoc]

/-- The actual identity input map gives the identity mapped-model morphism. -/
theorem sourceModelMappedMap_id {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) : sourceModelMappedMap F p p (𝟙 _) = 𝟙 _ := by
  simp only [sourceModelMappedMap, SourceModel.derivedLift_id, Functor.map_id,
    Category.id_comp, Iso.inv_hom_id]

/-- The source comparison over a derived identity is a genuine homotopy isomorphism. -/
def sourceModelHomotopyComparisonIso {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p q : SourceModel X) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj p.complex ≅
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj q.complex := by
  have h : IsIso (DerivedCategory.Qh.map (p.derivedLift q (𝟙 _))) := by
    rw [SourceModel.derivedLift_readback]
    dsimp only [SourceModel.derivedComparison]
    infer_instance
  letI := h
  letI := sourceKProjective_isIso_of_Qh_map_isIso p.complex q.complex (p.derivedLift q (𝟙 _))
  exact asIso (p.derivedLift q (𝟙 _))

/-- Map the earned source homotopy comparison through the actual additive coefficient functor. -/
def sourceModelMappedComparisonIso {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p q : SourceModel X) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj p.complex) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj q.complex) :=
  (modelHomotopyValueObjIso F p.complex).symm ≪≫
    (modelHomotopyValue F).mapIso (sourceModelHomotopyComparisonIso p q) ≪≫
    modelHomotopyValueObjIso F q.complex

/-- The earned comparison has the actual mapped source identity-lift characterization. -/
theorem sourceModelMappedComparisonIso_hom {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p q : SourceModel X) :
    (sourceModelMappedComparisonIso F p q).hom = sourceModelMappedMap F p q (𝟙 _) := rfl

/-- Actual model comparisons are reflexive, with no supplied comparison identity law. -/
theorem sourceModelMappedComparisonIso_refl {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) : sourceModelMappedComparisonIso F p p = Iso.refl _ := by
  apply Iso.ext
  rw [sourceModelMappedComparisonIso_hom, sourceModelMappedMap_id]
  rfl

/-- Actual model comparisons are transitive, earned from native source lift composition. -/
theorem sourceModelMappedComparisonIso_comp {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p q r : SourceModel X) :
    sourceModelMappedComparisonIso F p q ≪≫ sourceModelMappedComparisonIso F q r =
      sourceModelMappedComparisonIso F p r := by
  apply Iso.ext
  simp only [Iso.trans_hom, sourceModelMappedComparisonIso_hom,
    ← sourceModelMappedMap_comp, Category.id_comp]

/-- Changing the actual models at either endpoint commutes with the mapped derived input map. -/
theorem sourceModelMappedComparison_naturality
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (p p' : SourceModel X) (q q' : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    (sourceModelMappedComparisonIso F p p').hom ≫ sourceModelMappedMap F p' q' h =
      sourceModelMappedMap F p q h ≫ (sourceModelMappedComparisonIso F q q').hom := by
  rw [sourceModelMappedComparisonIso_hom, sourceModelMappedComparisonIso_hom,
    ← sourceModelMappedMap_comp, ← sourceModelMappedMap_comp,
    Category.id_comp, Category.comp_id]

/-- A full-derived functor built from an actual family computes by any genuine source model. -/
def sourceDerivedComputeAnyModel (P : SourceModelFamily (R := R))
    {X : CochainComplex (ModuleCat.{u} R) ℤ} (p : SourceModel X) :
    (sourceDerivedFunctor F P).obj (DerivedCategory.Q.obj X) ≅
      DerivedCategory.Q.obj ((F.mapHomologicalComplex (.up ℤ)).obj p.complex) :=
  sourceDerivedComputationObj F P X ≪≫ sourceModelMappedComparisonIso F (P X) p

/-- The actual family computation reads the uniquely lifted source-model map. -/
theorem sourceDerivedComputationObj_naturality (P : SourceModelFamily (R := R))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (f : X ⟶ Y) :
    (sourceDerivedFunctor F P).map (DerivedCategory.Q.map f) ≫
        (sourceDerivedComputationObj F P Y).hom =
      (sourceDerivedComputationObj F P X).hom ≫
        sourceModelMappedMap F (P X) (P Y) (DerivedCategory.Q.map f) := by
  rw [sourceDerivedComputation_map]
  simp only [sourceDerivedComputationObj, sourceModelMappedMap, Iso.trans_hom,
    Category.assoc, Iso.inv_hom_id_app_assoc, Iso.hom_inv_id_assoc]

/-- Computation by arbitrary actual endpoint models is natural in the original input cochain map. -/
theorem sourceDerivedComputeAnyModel_naturality (P : SourceModelFamily (R := R))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (p : SourceModel X) (q : SourceModel Y)
    (f : X ⟶ Y) :
    (sourceDerivedFunctor F P).map (DerivedCategory.Q.map f) ≫
        (sourceDerivedComputeAnyModel F P q).hom =
      (sourceDerivedComputeAnyModel F P p).hom ≫
        sourceModelMappedMap F p q (DerivedCategory.Q.map f) := by
  simp only [sourceDerivedComputeAnyModel, Iso.trans_hom, ← Category.assoc]
  rw [sourceDerivedComputationObj_naturality]
  rw [Category.assoc, ← sourceModelMappedComparison_naturality]

end ModuleCat.DerivedTensor.UnboundedScalar
