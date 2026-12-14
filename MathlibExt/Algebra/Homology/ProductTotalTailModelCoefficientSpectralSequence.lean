/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelCoefficient
public import MathlibExt.Algebra.Homology.ProductTotalTailModelSpectralSequence

/-!
# Coefficient naturality of the full original spectral model

The original bicomplex maps and independently constructed native kernel maps
commute with the entire interval-diagram comparison. Native interval quotient
and homology maps therefore give the same spectral-object square and every
spectral-sequence page square. Identities and composition retain the original
coefficient arrows, without requiring their invertibility.

The resulting natural isomorphism compares the original and native spectral
sequences as coefficient diagrams. All pages use the existing recipe, degree
convention and actual successor homology isomorphisms.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex
open scoped ZeroObject
open CategoryTheory.Abelian.SpectralObject

universe uC vC uJ vJ

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (A : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (A.obj j).HasTotal (.down ℤ)]
  (hnegA : ∀ (j : J) (i r : ℤ), r < 0 → IsZero (((A.obj j).X i).X r))

local notation "M" j => A.obj (Opposite.unop j)
local notation "hM" j => hnegA (Opposite.unop j)
local notation "eO" j => productTotalSpectralObjectModelIso (M j) (hM j)
local notation "eS" j => productTotalSpectralSequenceModelIso (M j) (hM j)
local notation "O₀" j => (M j).dualResolutionTailSpectralObject
local notation "O₁" j => productTotalKernelSpectralObject (M j) (hM j)
local notation "S₀" j => (M j).dualResolutionTailSpectralSequence
local notation "S₁" j => productTotalKernelSpectralSequence (M j) (hM j)

/-- Actual native interval coefficient maps preserve the original homology boundaries. -/
def productTotalKernelSpectralObjectCoefficientHom {j k : Jᵒᵖ} (f : j ⟶ k) :
    O₁ j ⟶ O₁ k :=
  ofMonicComplexDiagramMap
    (fun t => productTotalNativeEIntTailFunctor_map_mono (M j) (hM j) t)
    (fun t => productTotalNativeEIntTailFunctor_map_mono (M k) (hM k) t)
    (productTotalNativeEIntCoefficientHom A hnegA f)

/-- The original full interval map commutes with the earned spectral-object model. -/
@[reassoc]
theorem productTotalSpectralObjectModelIso_coefficient {j k : Jᵒᵖ} (f : j ⟶ k) :
    ResolutionProductTailComplexMorphism.spectralObjectHom (A.map f.unop) ≫ (eO k).hom =
      (eO j).hom ≫ productTotalKernelSpectralObjectCoefficientHom A hnegA f := by
  let hF := fun {i l : EInt} (t : i ⟶ l) => (M j).dualResolutionTailEIntFunctor_map_mono t
  let hG := fun {i l : EInt} (t : i ⟶ l) =>
    productTotalNativeEIntTailFunctor_map_mono (M k) (hM k) t
  simpa only [ResolutionProductTailComplexMorphism.spectralObjectHom,
    productTotalSpectralObjectModelIso, productTotalKernelSpectralObjectCoefficientHom,
    ofMonicComplexDiagramMap_comp] using
    congrArg (fun η : (M j).dualResolutionTailEIntFunctor ⟶
        productTotalNativeEIntTailFunctor (M k) (hM k) =>
      ofMonicComplexDiagramMap hF hG η)
      (productTotalEIntTailModelIso_coefficient A hnegA f)

/-- The inverse spectral model retains the same actual original coefficient morphism. -/
@[reassoc]
theorem productTotalSpectralObjectModelIso_inverse_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) :
    productTotalKernelSpectralObjectCoefficientHom A hnegA f ≫ (eO k).inv =
      (eO j).inv ≫ ResolutionProductTailComplexMorphism.spectralObjectHom (A.map f.unop) := by
  apply (cancel_mono (eO k).hom).1
  simpa only [Category.assoc, Iso.inv_hom_id, Iso.inv_hom_id_assoc, Category.comp_id] using
    (congrArg (fun g => (eO j).inv ≫ g)
      (productTotalSpectralObjectModelIso_coefficient A hnegA f)).symm

/-- The actual coefficient spectral-object map gives a full native sequence morphism. -/
def productTotalKernelSpectralSequenceCoefficientHom {j k : Jᵒᵖ} (f : j ⟶ k) :
    S₁ j ⟶ S₁ k :=
  (productTotalKernelSpectralObjectCoefficientHom A hnegA f).spectralSequenceMap
    coreE₁DecreasingCohomological

/-- The original full sequence morphism commutes with the same native model comparison. -/
@[reassoc]
theorem productTotalSpectralSequenceModelIso_coefficient {j k : Jᵒᵖ} (f : j ⟶ k) :
    ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop) ≫ (eS k).hom =
      (eS j).hom ≫ productTotalKernelSpectralSequenceCoefficientHom A hnegA f := by
  simpa only [ResolutionProductTailComplexMorphism.spectralSequenceHom,
    productTotalSpectralSequenceModelIso, productTotalKernelSpectralSequenceCoefficientHom,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp] using
    congrArg (fun g => g.spectralSequenceMap coreE₁DecreasingCohomological)
      (productTotalSpectralObjectModelIso_coefficient A hnegA f)

/-- Every inverse page comparison preserves the actual original full sequence morphism. -/
@[reassoc]
theorem productTotalSpectralSequenceModelIso_inverse_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) :
    productTotalKernelSpectralSequenceCoefficientHom A hnegA f ≫ (eS k).inv =
      (eS j).inv ≫ ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop) := by
  simpa only [ResolutionProductTailComplexMorphism.spectralSequenceHom,
    productTotalSpectralSequenceModelIso, productTotalKernelSpectralSequenceCoefficientHom,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp] using
    congrArg (fun g => g.spectralSequenceMap coreE₁DecreasingCohomological)
      (productTotalSpectralObjectModelIso_inverse_coefficient A hnegA f)

/-- Identity coefficients retain every original native page and successor map. -/
@[simp]
theorem productTotalKernelSpectralSequenceCoefficientHom_id (j : Jᵒᵖ) :
    productTotalKernelSpectralSequenceCoefficientHom A hnegA (𝟙 j) = 𝟙 (S₁ j) := by
  simp only [productTotalKernelSpectralSequenceCoefficientHom,
    productTotalKernelSpectralObjectCoefficientHom, productTotalNativeEIntCoefficientHom_id,
    ofMonicComplexDiagramMap_id,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_id]

/-- Full native sequence coefficient maps compose with the original arrows. -/
theorem productTotalKernelSpectralSequenceCoefficientHom_comp {j k l : Jᵒᵖ}
    (f : j ⟶ k) (g : k ⟶ l) :
    productTotalKernelSpectralSequenceCoefficientHom A hnegA (f ≫ g) =
      productTotalKernelSpectralSequenceCoefficientHom A hnegA f ≫
        productTotalKernelSpectralSequenceCoefficientHom A hnegA g := by
  simp only [productTotalKernelSpectralSequenceCoefficientHom,
    productTotalKernelSpectralObjectCoefficientHom, productTotalNativeEIntCoefficientHom_comp,
    ofMonicComplexDiagramMap_comp,
    CategoryTheory.Abelian.SpectralObject.Hom.spectralSequenceMap_comp]

/-- Every actual page component preserves the original coefficient model square. -/
theorem productTotalSpectralSequenceModelIso_coefficient_f {j k : Jᵒᵖ} (f : j ⟶ k)
    (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    ((ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop)).hom r hr).f pq ≫
        ((eS k).hom.hom r hr).f pq =
      ((eS j).hom.hom r hr).f pq ≫
        ((productTotalKernelSpectralSequenceCoefficientHom A hnegA f).hom r hr).f pq := by
  simpa only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] using
    congrArg (fun g => (g.hom r hr).f pq)
      (productTotalSpectralSequenceModelIso_coefficient A hnegA f)

/-- Every inverse page component retains the original coefficient map. -/
theorem productTotalSpectralSequenceModelIso_inverse_coefficient_f
    {j k : Jᵒᵖ} (f : j ⟶ k) (r : ℤ) (hr : 1 ≤ r) (pq : ℤ × ℤ) :
    ((productTotalKernelSpectralSequenceCoefficientHom A hnegA f).hom r hr).f pq ≫
        ((eS k).inv.hom r hr).f pq =
      ((eS j).inv.hom r hr).f pq ≫
        ((ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop)).hom r hr).f
          pq := by
  simpa only [SpectralSequence.comp_hom, HomologicalComplex.comp_f] using
    congrArg (fun g => (g.hom r hr).f pq)
      (productTotalSpectralSequenceModelIso_inverse_coefficient A hnegA f)

/-- The actual coefficient map retains the native homology compatibility at every successor. -/
@[reassoc]
theorem productTotalKernelSpectralSequenceCoefficientHom_successor
    {j k : Jᵒᵖ} (f : j ⟶ k) (r r' : ℤ) (pq : ℤ × ℤ)
    (hrr' : r + 1 = r') (hr : 1 ≤ r) :
    homologyMap ((productTotalKernelSpectralSequenceCoefficientHom A hnegA f).hom r hr) pq ≫
        ((S₁ k).iso r r' pq hrr' hr).hom =
      ((S₁ j).iso r r' pq hrr' hr).hom ≫
        ((productTotalKernelSpectralSequenceCoefficientHom A hnegA f).hom r' (by omega)).f pq :=
  (productTotalKernelSpectralSequenceCoefficientHom A hnegA f).comm r r' pq hrr' hr

/-- The original coefficient arrows form their actual full spectral-sequence diagram. -/
def productTotalOriginalCoefficientSpectralSequenceFunctor :
    Jᵒᵖ ⥤ SpectralSequence C (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj j := S₀ j
  map f := ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop)
  map_id j := by
    simp only [CategoryTheory.unop_id, Functor.map_id,
      ResolutionProductTailComplexMorphism.spectralSequenceHom_id]
  map_comp f g := by
    simp only [CategoryTheory.unop_comp, Functor.map_comp,
      ResolutionProductTailComplexMorphism.spectralSequenceHom_comp]

/-- The independent native kernel coefficient arrows form the same-shaped sequence diagram. -/
def productTotalKernelCoefficientSpectralSequenceFunctor :
    Jᵒᵖ ⥤ SpectralSequence C (fun r => ComplexShape.up' ((r, 1 - r) : ℤ × ℤ)) 1 where
  obj j := S₁ j
  map f := productTotalKernelSpectralSequenceCoefficientHom A hnegA f
  map_id j := productTotalKernelSpectralSequenceCoefficientHom_id A hnegA j
  map_comp f g := productTotalKernelSpectralSequenceCoefficientHom_comp A hnegA f g

/-- The earned original/native model comparison is natural for the actual coefficient diagram. -/
def productTotalCoefficientSpectralSequenceModelNatIso :
    productTotalOriginalCoefficientSpectralSequenceFunctor A ≅
      productTotalKernelCoefficientSpectralSequenceFunctor A hnegA :=
  NatIso.ofComponents (fun j => eS j)
    (fun {j k} f => productTotalSpectralSequenceModelIso_coefficient A hnegA f)

/-- The full native interval coefficient map retains cohomology of the same original total. -/
@[reassoc]
theorem productTotalKernelSpectralObjectCoefficientHom_full {j k : Jᵒᵖ}
    (f : j ⟶ k) (n : ℤ) :
    ((productTotalKernelSpectralObjectCoefficientHom A hnegA f).hom n).app
        (CategoryTheory.ComposableArrows.mk₁
          (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))) ≫
        (productTotalKernelFullHomologyIso (M k) (hM k) n).hom =
      (productTotalKernelFullHomologyIso (M j) (hM j) n).hom ≫
        homologyMap ((productTotalCoefficientComplexFunctor A).map f) n := by
  let I := CategoryTheory.ComposableArrows.mk₁
    (homOfLE (show (⊥ : EInt) ≤ ⊤ from bot_le))
  let γ := productTotalNativeEIntCoefficientHom A hnegA f
  let cj := cokernelZeroIsoTarget (X := (0 : CochainComplex C ℤ))
    (Y := (productTotalCoefficientComplexFunctor A).obj j)
  let ck := cokernelZeroIsoTarget (X := (0 : CochainComplex C ℤ))
    (Y := (productTotalCoefficientComplexFunctor A).obj k)
  have h : (intervalQuotientNatTrans γ).app I ≫ ck.hom =
      cj.hom ≫ (productTotalCoefficientComplexFunctor A).map f := by
    apply (cancel_epi (cokernel.π
      ((productTotalNativeEIntTailFunctor (M j) (hM j)).map I.hom))).1
    rw [intervalQuotientNatTrans_π_assoc]
    change (productTotalCoefficientComplexFunctor A).map f ≫
        cokernel.π (0 : (0 : CochainComplex C ℤ) ⟶
          (productTotalCoefficientComplexFunctor A).obj k) ≫ ck.hom =
      cokernel.π (0 : (0 : CochainComplex C ℤ) ⟶
        (productTotalCoefficientComplexFunctor A).obj j) ≫ cj.hom ≫
          (productTotalCoefficientComplexFunctor A).map f
    simp only [cj, ck, cokernelZeroIsoTarget_hom, cokernel.π_desc,
      cokernel.π_desc_assoc, Category.id_comp, Category.comp_id]
  simpa only [I, γ, cj, ck, productTotalKernelSpectralObjectCoefficientHom,
    ofMonicComplexDiagramMap_hom_app, productTotalKernelFullHomologyIso,
    Functor.mapIso_hom, homologyMap_comp] using congrArg (fun g => homologyMap g n) h

end HomologicalComplex₂
