/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ProductTotalTailModelCoefficientSpectralSequence
public import MathlibExt.Algebra.Homology.ProductTotalShiftTranslatedReaderEquality
public import MathlibExt.Algebra.Homology.ResolutionProductTailComplexPhase

/-!
# Original coefficient maps in the native first-page and shifted readers

The full original/native model square restricts to the same integer first-page
cochains. The old original bicomplex-map term comparison and the actual integer
phase give naturality of the entire physical row, in every integer degree.

The proved equality with the native shifted-column reader then gives its same
coefficient square in nonnegative resolution degree. The primitive column map,
native shift homology isomorphism and original homology-unop label all remain
the same maps. No row or shifted-reader compatibility is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe uC vC uJ vJ

namespace HomologicalComplex₂

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {J : Type uJ} [Category.{vJ} J]
  (A : J ⥤ HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
  [∀ j, (A.obj j).HasTotal (.down ℤ)]
  (hnegA : ∀ (j : J) (i r : ℤ), r < 0 → IsZero (((A.obj j).X i).X r))

local notation "M" j => A.obj (Opposite.unop j)
local notation "hM" j => hnegA (Opposite.unop j)
local notation "S" j => productTotalKernelSpectralSequence (M j) (hM j)
local notation "Φ" f => productTotalKernelSpectralSequenceCoefficientHom A hnegA f
local notation "R" j q => (M j).dualResolutionHorizontalHomologyComplex q
local notation "ρ" j q => productTotalKernelFirstPagePhysicalRowIso (M j) (hM j) q

/-- The actual full coefficient morphism restricts to the original native first-page cochains. -/
def productTotalKernelFirstPageCoefficientRowMap {j k : Jᵒᵖ} (f : j ⟶ k) (q : ℤ) :
    (S j).firstPageRow q ⟶ (S k).firstPageRow q :=
  SpectralSequence.firstPageRowMap ((Φ f).hom 1 le_rfl) q

/-- Every row coefficient component is the same actual native page-one component. -/
@[simp]
theorem productTotalKernelFirstPageCoefficientRowMap_f {j k : Jᵒᵖ}
    (f : j ⟶ k) (p q : ℤ) :
    (productTotalKernelFirstPageCoefficientRowMap A hnegA f q).f p =
      ((Φ f).hom 1 le_rfl).f (p, q) := rfl

/-- Restricting the original full model square preserves every integer first-page row. -/
theorem productTotalFirstPageRowModelIso_coefficient {j k : Jᵒᵖ} (f : j ⟶ k) (q : ℤ) :
    SpectralSequence.firstPageRowMap
        ((ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop)).hom
          1 le_rfl) q ≫ (productTotalFirstPageRowModelIso (M k) (hM k) q).hom =
      (productTotalFirstPageRowModelIso (M j) (hM j) q).hom ≫
        productTotalKernelFirstPageCoefficientRowMap A hnegA f q := by
  apply HomologicalComplex.hom_ext
  intro p
  change ((ResolutionProductTailComplexMorphism.spectralSequenceHom (A.map f.unop)).hom
        1 le_rfl).f (p, q) ≫
        ((productTotalSpectralSequenceModelIso (M k) (hM k)).hom.hom 1 le_rfl).f (p, q) =
      ((productTotalSpectralSequenceModelIso (M j) (hM j)).hom.hom 1 le_rfl).f (p, q) ≫
        ((Φ f).hom 1 le_rfl).f (p, q)
  exact productTotalSpectralSequenceModelIso_coefficient_f A hnegA f 1 le_rfl (p, q)

/-- The original integer phase commutes with the actual physical coefficient-row component. -/
theorem productTotalPhysicalCoefficientPhase {j k : Jᵒᵖ} (f : j ⟶ k) (p q : ℤ) :
    (ResolutionProductTailComplexMorphism.horizontalComplexMap (A.map f.unop) q).f p ≫
        ((R k q).verticalIntegerSignTwistIso q).hom.f p =
      ((R j q).verticalIntegerSignTwistIso q).hom.f p ≫
        (ResolutionProductTailComplexMorphism.horizontalComplexMap (A.map f.unop) q).f p := by
  change (ResolutionProductTailComplexMorphism.horizontalComplexMap (A.map f.unop) q).f p ≫
      ((p * q).negOnePow • 𝟙 _) =
    ((p * q).negOnePow • 𝟙 _) ≫
      (ResolutionProductTailComplexMorphism.horizontalComplexMap (A.map f.unop) q).f p
  rw [Linear.comp_units_smul, Linear.units_smul_comp, Category.comp_id, Category.id_comp]

/-- The actual entire physical-row cochain reader preserves the original coefficient map. -/
theorem productTotalKernelFirstPagePhysicalRowIso_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (q : ℤ) :
    productTotalKernelFirstPageCoefficientRowMap A hnegA f q ≫ (ρ k q).hom =
      (ρ j q).hom ≫
        ResolutionProductTailComplexMorphism.horizontalComplexMap (A.map f.unop) q := by
  apply HomologicalComplex.hom_ext
  intro p
  have hs := productTotalSpectralSequenceModelIso_inverse_coefficient_f A hnegA f
    1 le_rfl (p, q)
  have hr := ResolutionProductTailComplexMorphism.firstPageTerm_complexMap (A.map f.unop) p q
  have hp := productTotalPhysicalCoefficientPhase A f p q
  simp only [HomologicalComplex.comp_f, productTotalKernelFirstPageCoefficientRowMap_f,
    productTotalKernelFirstPagePhysicalRowIso_hom_f, Category.assoc]
  rw [reassoc_of% hs, reassoc_of% hr, hp]

/-- The same native first-page coefficient map preserves the actual shifted-column reader. -/
theorem productTotalKernelShiftedColumnReader_coefficient
    {j k : Jᵒᵖ} (f : j ⟶ k) (p : ℕ) (q : ℤ) :
    ((Φ f).hom 1 le_rfl).f ((p : ℤ), q) ≫
        (productTotalKernelFirstPagePrimitiveColumnIso (M k) (hM k) p q).hom ≫
        (productTotalNativeE1ColumnOriginalRowIso (M k) (hM k) p q).hom ≫
        ((M k).dualResolutionRowHomologyTermIso (p : ℤ) q).hom =
      (productTotalKernelFirstPagePrimitiveColumnIso (M j) (hM j) p q).hom ≫
        (productTotalNativeE1ColumnOriginalRowIso (M j) (hM j) p q).hom ≫
        ((M j).dualResolutionRowHomologyTermIso (p : ℤ) q).hom ≫
        (ResolutionProductTailComplexMorphism.horizontalComplexMap (A.map f.unop) q).f
          (p : ℤ) := by
  simpa only [HomologicalComplex.comp_f, productTotalKernelFirstPageCoefficientRowMap_f,
    productTotalKernelFirstPagePhysicalRowIso_hom_f_shiftReader, Category.assoc] using
    congrArg (fun g => g.f (p : ℤ))
      (productTotalKernelFirstPagePhysicalRowIso_coefficient A hnegA f q)

end HomologicalComplex₂
