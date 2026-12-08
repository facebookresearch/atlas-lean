/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.UnboundedScalar.SourceAugmentation
public import MathlibExt.Algebra.Homology.DerivedTensor.BaseChange.Composition

/-!
# Composition of arbitrary-unbounded derived scalar extension

An actual source K-projective remains K-projective after the first scalar extension.
It is therefore an identity source model for computing the second derived extension.
The existing native scalar-extension composition isomorphism then compares the iterated
value with extension by the composite ring map. No intermediate scalar-flatness or
ordinary augmentation QI is assumed.

Actual source homotopy lifts have cochain representatives through the native full
quotient. Their mapped cochain formulas prove input naturality of this comparison;
native localization extends it to the full derived category. Actual source-model
families are required data, and their global existence remains open separately.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.UnboundedScalar

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [HasDerivedCategory (ModuleCat.{u} R)] [HasDerivedCategory (ModuleCat.{u} S)]
  [HasDerivedCategory (ModuleCat.{u} T)]

local instance {A B : Type u} [CommRing A] [CommRing B] (f : A →+* B) :
    (BaseChange.extendModules.{u, u, 0} f).Additive := BaseChange.extendModules_additive f

/-- A second actual source model computes the already K-projective first scalar extension.
The second augmentation becomes a QI after scalar extension because both sources are K-projective. -/
def scalarIteratedSourceModelIso (f : R →+* S) (g : S →+* T)
    {X : CochainComplex (ModuleCat.{u} R) ℤ} (p : SourceModel X)
    (q : SourceModel (p.scalarComplex f)) :
    DerivedCategory.Q.obj (q.scalarComplex g) ≅ DerivedCategory.Q.obj (p.scalarComplex (g.comp f)) := by
  letI := scalarExtension_quasiIso_of_isKProjective g q.augmentation
  exact asIso (DerivedCategory.Q.map ((scalarComplexExtension g).map q.augmentation)) ≪≫
    DerivedCategory.Q.mapIso (BaseChange.extensionCompIso f g p.complex).symm

/-- Iterated derived scalar extension of an arbitrary-unbounded input computes by its actual first model. -/
def unboundedScalarCompObj (f : R →+* S) (g : S →+* T)
    (P : SourceModelFamily (R := R)) (Q : SourceModelFamily (R := S))
    (X : CochainComplex (ModuleCat.{u} R) ℤ) :
    (unboundedDerivedScalarExtension f P ⋙ unboundedDerivedScalarExtension g Q).obj
        (DerivedCategory.Q.obj X) ≅
      (unboundedDerivedScalarExtension (g.comp f) P).obj (DerivedCategory.Q.obj X) := by
  letI := scalarExtension_isKProjective f (P X).complex
  exact (sourceDerivedFunctor (BaseChange.extendModules.{u, u, 0} g) Q).mapIso
      (sourceDerivedComputationObj (BaseChange.extendModules.{u, u, 0} f) P X) ≪≫
    sourceDerivedComputeAnyModel (BaseChange.extendModules.{u, u, 0} g) Q
      (SourceModel.identity ((scalarComplexExtension f).obj (P X).complex)) ≪≫
    DerivedCategory.Q.mapIso (BaseChange.extensionCompIso f g (P X).complex).symm ≪≫
    (sourceDerivedComputationObj (BaseChange.extendModules.{u, u, 0} (g.comp f)) P X).symm

/-- The iterated scalar computation is natural in actual unbounded input-complex maps. -/
theorem unboundedScalarCompObj_naturality (f : R →+* S) (g : S →+* T)
    (P : SourceModelFamily (R := R)) (Q : SourceModelFamily (R := S))
    {X Y : CochainComplex (ModuleCat.{u} R) ℤ} (μ : X ⟶ Y) :
    (unboundedDerivedScalarExtension f P ⋙ unboundedDerivedScalarExtension g Q).map
        (DerivedCategory.Q.map μ) ≫ (unboundedScalarCompObj f g P Q Y).hom =
      (unboundedScalarCompObj f g P Q X).hom ≫
        (unboundedDerivedScalarExtension (g.comp f) P).map (DerivedCategory.Q.map μ) := by
  let F := BaseChange.extendModules.{u, u, 0} f
  let G := BaseChange.extendModules.{u, u, 0} g
  let H := BaseChange.extendModules.{u, u, 0} (g.comp f)
  let Lg := sourceDerivedFunctor G Q
  let φ := (P X).cochainLift (P Y) (DerivedCategory.Q.map μ)
  have hφ := (P X).cochainLift_quotient (P Y) (DerivedCategory.Q.map μ)
  letI := scalarExtension_isKProjective f (P X).complex
  letI := scalarExtension_isKProjective f (P Y).complex
  let pX := SourceModel.identity ((scalarComplexExtension f).obj (P X).complex)
  let pY := SourceModel.identity ((scalarComplexExtension f).obj (P Y).complex)
  let E₁X := sourceDerivedComputationObj F P X
  let E₁Y := sourceDerivedComputationObj F P Y
  let E₂X := sourceDerivedComputeAnyModel G Q pX
  let E₂Y := sourceDerivedComputeAnyModel G Q pY
  let E₃X := sourceDerivedComputationObj H P X
  let E₃Y := sourceDerivedComputationObj H P Y
  let Cₓ := BaseChange.extensionCompIso f g (P X).complex
  let Cᵧ := BaseChange.extensionCompIso f g (P Y).complex
  have hF : (sourceDerivedFunctor F P).map (DerivedCategory.Q.map μ) ≫ E₁Y.hom =
      E₁X.hom ≫ DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ) := by
    rw [sourceDerivedComputationObj_naturality,
      sourceModelMappedMap_homotopy_lift F (P X) (P Y) _ φ hφ]
  have hG : Lg.map (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ)) ≫
      E₂Y.hom = E₂X.hom ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map φ)) := by
    rw [sourceDerivedComputeAnyModel_naturality, sourceModelMappedMap_identity_source]
  have hH : (sourceDerivedFunctor H P).map (DerivedCategory.Q.map μ) ≫ E₃Y.hom =
      E₃X.hom ≫ DerivedCategory.Q.map ((H.mapHomologicalComplex (.up ℤ)).map φ) := by
    rw [sourceDerivedComputationObj_naturality,
      sourceModelMappedMap_homotopy_lift H (P X) (P Y) _ φ hφ]
  have hC : DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map
        ((F.mapHomologicalComplex (.up ℤ)).map φ)) ≫ DerivedCategory.Q.map Cᵧ.inv =
      DerivedCategory.Q.map Cₓ.inv ≫
        DerivedCategory.Q.map ((H.mapHomologicalComplex (.up ℤ)).map φ) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (DerivedCategory.Q.map) ((BaseChange.extensionCompNatIso f g).inv.naturality φ)
  have hLF : Lg.map ((sourceDerivedFunctor F P).map (DerivedCategory.Q.map μ)) ≫
      Lg.map E₁Y.hom = Lg.map E₁X.hom ≫
        Lg.map (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ)) := by
    simpa only [Functor.map_comp] using congrArg Lg.map hF
  apply (cancel_mono E₃Y.hom).1
  change Lg.map ((sourceDerivedFunctor F P).map (DerivedCategory.Q.map μ)) ≫
      (Lg.map E₁Y.hom ≫ E₂Y.hom ≫ DerivedCategory.Q.map Cᵧ.inv ≫ E₃Y.inv) ≫ E₃Y.hom =
    (Lg.map E₁X.hom ≫ E₂X.hom ≫ DerivedCategory.Q.map Cₓ.inv ≫ E₃X.inv) ≫
      (sourceDerivedFunctor H P).map (DerivedCategory.Q.map μ) ≫ E₃Y.hom
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hH]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  calc
    _ = Lg.map E₁X.hom ≫
        Lg.map (DerivedCategory.Q.map ((F.mapHomologicalComplex (.up ℤ)).map φ)) ≫
        E₂Y.hom ≫ DerivedCategory.Q.map Cᵧ.inv := by
      simpa only [Category.assoc] using congrArg
        (fun k => k ≫ E₂Y.hom ≫ DerivedCategory.Q.map Cᵧ.inv) hLF
    _ = Lg.map E₁X.hom ≫ E₂X.hom ≫
        DerivedCategory.Q.map ((G.mapHomologicalComplex (.up ℤ)).map
          ((F.mapHomologicalComplex (.up ℤ)).map φ)) ≫ DerivedCategory.Q.map Cᵧ.inv := by
      simpa only [Category.assoc] using congrArg
        (fun k => Lg.map E₁X.hom ≫ k ≫ DerivedCategory.Q.map Cᵧ.inv) hG
    _ = _ := by
      simpa only [Category.assoc] using congrArg (fun k => Lg.map E₁X.hom ≫ E₂X.hom ≫ k) hC

/-- The actual cochain-representative comparison for the two full-derived scalar functors. -/
def unboundedScalarCompOnComplexes (f : R →+* S) (g : S →+* T)
    (P : SourceModelFamily (R := R)) (Q : SourceModelFamily (R := S)) :
    DerivedCategory.Q ⋙ (unboundedDerivedScalarExtension f P ⋙ unboundedDerivedScalarExtension g Q) ≅
      DerivedCategory.Q ⋙ unboundedDerivedScalarExtension (g.comp f) P :=
  NatIso.ofComponents (unboundedScalarCompObj f g P Q)
    (fun {X Y} μ => unboundedScalarCompObj_naturality f g P Q μ)

/-- Native localization earns full-derived scalar composition for arbitrary unbounded inputs.
Neither scalar map is required to be flat; the two actual source families are the existence data. -/
def unboundedDerivedScalarCompIso (f : R →+* S) (g : S →+* T)
    (P : SourceModelFamily (R := R)) (Q : SourceModelFamily (R := S)) :
    unboundedDerivedScalarExtension f P ⋙ unboundedDerivedScalarExtension g Q ≅
      unboundedDerivedScalarExtension (g.comp f) P :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (.up ℤ))
    (DerivedCategory.Q ⋙ (unboundedDerivedScalarExtension f P ⋙ unboundedDerivedScalarExtension g Q))
    (DerivedCategory.Q ⋙ unboundedDerivedScalarExtension (g.comp f) P) _ _
    (unboundedScalarCompOnComplexes f g P Q)

end ModuleCat.DerivedTensor.UnboundedScalar
