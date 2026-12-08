/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.AdjointTransport

/-!
# Actual arbitrary-unbounded source K-projective models

A model consists of an actual unbounded cochain complex, genuine source K-projectivity,
and its actual QI augmentation to the input. No output scalar-extension QI or model
comparison is supplied. Native derived-Hom bijectivity uniquely lifts actual derived
maps between two such models into the source homotopy category.

The scalar value is the actual extension of the source model. Its K-projectivity is
proved by the exact-restriction adjunction, and its derived object does not identify
ordinary nonflat scalar augmentation with derived scalar extension. Objectwise existence
of these models for every input is a separate open prerequisite.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R S : Type u} [CommRing R] [CommRing S]

/-- An actual arbitrary-unbounded K-projective source replacement with its genuine input augmentation. -/
structure SourceModel (X : CochainComplex (ModuleCat.{u} R) ℤ) where
  complex : CochainComplex (ModuleCat.{u} R) ℤ
  sourceKProjective : complex.IsKProjective
  augmentation : complex ⟶ X
  sourceQuasiIso : QuasiIso augmentation

attribute [instance] SourceModel.sourceKProjective SourceModel.sourceQuasiIso

/-- The actual extended source model remains unbounded K-projective by the earned scalar transport theorem. -/
def SourceModel.scalarComplex (f : R →+* S) {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) : CochainComplex (ModuleCat.{u} S) ℤ :=
  (scalarComplexExtension f).obj p.complex

instance SourceModel.scalarKProjective (f : R →+* S) {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) : (p.scalarComplex f).IsKProjective :=
  scalarExtension_isKProjective f p.complex

section DerivedSource

variable [HasDerivedCategory (ModuleCat.{u} R)]

/-- The actual source QI augmentation localizes to the input in the source derived category. -/
def SourceModel.derivedAugmentationIso {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) :
    DerivedCategory.Qh.obj ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj p.complex) ≅
      DerivedCategory.Q.obj X :=
  (DerivedCategory.quotientCompQhIso (ModuleCat.{u} R)).app p.complex ≪≫
    asIso (DerivedCategory.Q.map p.augmentation)

/-- The actual canonical derived map between the source replacement objects. -/
def SourceModel.derivedComparison {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    DerivedCategory.Qh.obj ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj p.complex) ⟶
      DerivedCategory.Qh.obj ((HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj q.complex) :=
  p.derivedAugmentationIso.hom ≫ h ≫ q.derivedAugmentationIso.inv

/-- Native K-projective derived-Hom bijectivity lifts the actual comparison into the homotopy category. -/
def SourceModel.derivedLift {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj p.complex ⟶
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj q.complex :=
  ((CochainComplex.IsKProjective.Qh_map_bijective p.complex _).surjective
    (p.derivedComparison q h)).choose

/-- The actual derived lift has its original common-augmentation characterization. -/
@[reassoc]
theorem SourceModel.derivedLift_readback {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y) :
    DerivedCategory.Qh.map (p.derivedLift q h) = p.derivedComparison q h :=
  ((CochainComplex.IsKProjective.Qh_map_bijective p.complex _).surjective
    (p.derivedComparison q h)).choose_spec

/-- Every lift with the actual source-augmentation characterization equals the native chosen lift. -/
theorem SourceModel.derivedLift_unique {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y)
    (φ : (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj p.complex ⟶
      (HomotopyCategory.quotient (ModuleCat.{u} R) (.up ℤ)).obj q.complex)
    (hφ : DerivedCategory.Qh.map φ = p.derivedComparison q h) : φ = p.derivedLift q h :=
  (CochainComplex.IsKProjective.Qh_map_bijective p.complex _).injective
    (hφ.trans (p.derivedLift_readback q h).symm)

/-- Actual derived lifts compose through the intermediate source model, with no coherence premise. -/
theorem SourceModel.derivedLift_comp {X Y Z : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) (q : SourceModel Y) (r : SourceModel Z)
    (h : DerivedCategory.Q.obj X ⟶ DerivedCategory.Q.obj Y)
    (k : DerivedCategory.Q.obj Y ⟶ DerivedCategory.Q.obj Z) :
    p.derivedLift r (h ≫ k) = p.derivedLift q h ≫ q.derivedLift r k := by
  apply (CochainComplex.IsKProjective.Qh_map_bijective p.complex _).injective
  rw [Functor.map_comp, SourceModel.derivedLift_readback, SourceModel.derivedLift_readback,
    SourceModel.derivedLift_readback]
  simp only [SourceModel.derivedComparison, Category.assoc, Iso.inv_hom_id_assoc]

/-- The chosen lift over the identity derived map is the actual homotopy identity. -/
theorem SourceModel.derivedLift_id {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) : p.derivedLift p (𝟙 (DerivedCategory.Q.obj X)) = 𝟙 _ := by
  apply (CochainComplex.IsKProjective.Qh_map_bijective p.complex _).injective
  rw [SourceModel.derivedLift_readback, Functor.map_id]
  simp only [SourceModel.derivedComparison, Category.id_comp, Iso.hom_inv_id]

end DerivedSource

section DerivedTarget

variable [HasDerivedCategory (ModuleCat.{u} S)]

/-- The actual scalar-extension value of a genuine arbitrary-unbounded source model. -/
def SourceModel.scalarDerivedValue (f : R →+* S) {X : CochainComplex (ModuleCat.{u} R) ℤ}
    (p : SourceModel X) : DerivedCategory (ModuleCat.{u} S) :=
  DerivedCategory.Q.obj (p.scalarComplex f)

end DerivedTarget

end ModuleCat.DerivedTensor.UnboundedScalar
