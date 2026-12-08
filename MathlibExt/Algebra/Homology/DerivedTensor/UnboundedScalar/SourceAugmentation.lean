/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.DerivedNaturality

/-!
# Source augmentations and actual cochain lifts for arbitrary-unbounded models

An already K-projective source is its own model. An actual cochain lift commuting with
the two genuine source augmentations represents the uniquely characterized derived
input lift. Consequently its mapped model morphism is exactly the native mapped cochain
morphism. This supplies computation formulas rather than an assumed desired comparison.

The actual family augmentations form a homotopy-category natural transformation. Applying
any additive coefficient functor gives the comparison to its ordinary mapped cochain
input, without claiming that this comparison is a QI under nonflat scalar extension.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u uD vD

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R : Type u} [CommRing R]

/-- A genuinely arbitrary-unbounded K-projective complex is an actual source model of itself. -/
def SourceModel.identity (X : CochainComplex (ModuleCat.{u} R) ℤ) [X.IsKProjective] : SourceModel X where
  complex := X
  sourceKProjective := inferInstance
  augmentation := 𝟙 X
  sourceQuasiIso := inferInstance

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- An actual cochain representative of the native derived input lift, chosen through the full quotient. -/
def SourceModel.cochainLift {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) : p.complex ⟶ q.complex :=
  (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).preimage (p.derivedLift q h)

/-- The cochain representative has the actual chosen homotopy-class readback. -/
theorem SourceModel.cochainLift_quotient {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map (p.cochainLift q h) =
      p.derivedLift q h := Functor.map_preimage _ _

/-- An actual augmentation-commuting cochain lift is the unique native source homotopy lift. -/
theorem SourceModel.derivedLift_quotient_map
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (p : SourceModel X) (q : SourceModel Y)
    (f : X ⟶ Y) (φ : p.complex ⟶ q.complex)
    (hφ : φ ≫ q.augmentation = p.augmentation ≫ f) :
    p.derivedLift q (DerivedCategory.Q.map f) =
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map φ := by
  symm
  apply p.derivedLift_unique q (DerivedCategory.Q.map f)
  apply (cancel_mono q.derivedAugmentationIso.hom).1
  simp only [SourceModel.derivedComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  change DerivedCategory.Qh.map
      ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map φ) ≫
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app q.complex ≫
      DerivedCategory.Q.map q.augmentation =
    (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app p.complex ≫
      DerivedCategory.Q.map p.augmentation ≫ DerivedCategory.Q.map f
  rw [← Category.assoc, (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality φ,
    Category.assoc, ← Functor.map_comp, hφ, Functor.map_comp]

/-- The actual source augmentations are natural in the homotopy category, by source Qh injectivity. -/
def sourceReplacementAugmentation (P : SourceModelFamily (R := R)) :
    sourceReplacementFunctor P ⟶ HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ) where
  app X := (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map (P X).augmentation
  naturality {X Y} f := by
    apply (CochainComplex.IsKProjective.Qh_map_bijective (P X).complex _).injective
    rw [Functor.map_comp, Functor.map_comp, sourceReplacementFunctor_map_readback]
    apply (cancel_mono ((DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app Y)).1
    simp only [Category.assoc]
    rw [(DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality (P Y).augmentation,
      (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality f]
    change (P X).derivedAugmentationIso.hom ≫ DerivedCategory.Q.map f ≫
        (P Y).derivedAugmentationIso.inv ≫ (P Y).derivedAugmentationIso.hom =
      DerivedCategory.Qh.map
          ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map (P X).augmentation) ≫
        (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.app X ≫ DerivedCategory.Q.map f
    rw [Iso.inv_hom_id_assoc]
    rw [(DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).hom.naturality (P X).augmentation]
    rfl

variable {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory D]
  (F : ModuleCat.{u} R ⥤ D) [F.Additive]

/-- Any actual cochain representative of the source homotopy lift gives its native mapped cochain formula. -/
theorem sourceModelMappedMap_homotopy_lift
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) (φ : p.complex ⟶ q.complex)
    (hφ : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).map φ = p.derivedLift q h) :
    sourceModelMappedMap F p q h = DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
  rw [sourceModelMappedMap, ← hφ]
  apply (cancel_epi (modelHomotopyValueObjIso F p.complex).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (modelHomotopyValueIso F).hom.naturality φ

/-- An actual cochain source lift is mapped by the native complex functor, with no coefficient exactness. -/
theorem sourceModelMappedMap_cochain_lift
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (p : SourceModel X) (q : SourceModel Y)
    (f : X ⟶ Y) (φ : p.complex ⟶ q.complex)
    (hφ : φ ≫ q.augmentation = p.augmentation ≫ f) :
    sourceModelMappedMap F p q (DerivedCategory.Q.map f) =
      DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
  rw [sourceModelMappedMap, SourceModel.derivedLift_quotient_map p q f φ hφ]
  apply (cancel_epi (modelHomotopyValueObjIso F p.complex).hom).1
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  exact (modelHomotopyValueIso F).hom.naturality φ

/-- On an actual K-projective input, the mapped model map is its ordinary mapped cochain map. -/
theorem sourceModelMappedMap_identity_source
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} [X.IsKProjective] [Y.IsKProjective] (f : X ⟶ Y) :
    sourceModelMappedMap F (SourceModel.identity X) (SourceModel.identity Y)
        (DerivedCategory.Q.map f) = DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map f) :=
  sourceModelMappedMap_cochain_lift F _ _ f f (by
    simp only [SourceModel.identity, Category.comp_id, Category.id_comp])

/-- The actual augmentation comparison to the ordinary coefficient complex; it is not asserted to be a QI. -/
def sourceModelOrdinaryAugmentation (P : SourceModelFamily (R := R)) :
    sourceModelValue F P ⟶ F.mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight (sourceReplacementAugmentation P) (modelHomotopyValue F) ≫
    (modelHomotopyValueIso F).hom

end ModuleCat.DerivedTensor.UnboundedScalar
