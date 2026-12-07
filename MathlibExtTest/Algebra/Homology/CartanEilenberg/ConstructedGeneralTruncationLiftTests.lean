/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.ConstructedSmartTruncationComparison
public import MathlibExtTest.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoTransportTests

/-!
# Constructed CE truncation comparisons for a mapping-cone input

The input is the rational singleton with its contractible identity cone
adjoined. It has a genuine mapping-cone differential and a strict lower term
bound of minus one. Given its original CE resolution records and the records
of its actual smart truncations, the general strict comparison construction
supplies both maps and their original augmentation equations.

The clients then use those constructed maps for independent CE versus
canonical truncation-filtration agreement. No comparison map, filtration
equality, output isomorphism or nonzero higher cohomology is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w wG

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.InjectiveCartanEilenbergResolutionInt

namespace ConstructedGeneralTruncationLiftTests

abbrev C := ModuleCat ℚ
abbrev A := BoundedModelQuasiIsoTransportTests.rationalEnlarged

/-- The actual mapping-cone input has the required strict termwise bound. -/
instance mappingConeInput_strictlyGE : A.IsStrictlyGE (-1) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro i hi
  have hs : IsZero (BoundedModelQuasiIsoTransportTests.rationalSingle.X i) :=
    BoundedModelQuasiIsoTransportTests.rationalSingle.isZero_of_isStrictlyGE 0 i (by omega)
  have hc : IsZero (BoundedModelQuasiIsoTransportTests.rationalCone.X i) := by
    rw [CochainComplex.mappingCone.isZero_X_iff]
    exact ⟨BoundedModelQuasiIsoTransportTests.rationalSingle.
      isZero_of_isStrictlyGE 0 (i + 1) (by omega), hs⟩
  exact IsZero.of_iso (biprod_isZero_iff.2 ⟨hs, hc⟩)
    (Limits.mapBiprod (eval C (.up ℤ) i)
      BoundedModelQuasiIsoTransportTests.rationalSingle
      BoundedModelQuasiIsoTransportTests.rationalCone)

variable [HasDerivedCategory.{w} C] [IsGrothendieckAbelian.{wG} C]
  (P : CochainComplex.InjectiveCartanEilenbergResolutionInt A)

/-- The strict comparison of the non-single input's original CE resolutions is constructed. -/
theorem generalInputAugmentationClient
    (Q : CochainComplex.InjectiveCartanEilenbergResolutionInt A) :
    colZeroMap (CategoryTheory.CartanEilenbergResolutionInt.strictComparisonLift P Q (𝟙 A.op)) ≫
        Q.aug = P.aug := by
  simpa only [Category.comp_id] using
    CategoryTheory.CartanEilenbergResolutionInt.strictComparisonLift_augmentation P Q (𝟙 A.op)

/-- The actual upper and lower maps are constructed from their original CE model data. -/
def mappingConeInputLiftData (q : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    SmartTruncationLiftData P q := constructedSmartTruncationLiftData P q U V

/-- Both literal cochain augmentation equations hold for the constructed maps. -/
theorem generalInputTruncationAugmentationClient (q : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    (colZeroMap (mappingConeInputLiftData P q U V).upperLift ≫ U.aug =
      P.aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op) ∧
    (colZeroMap (mappingConeInputLiftData P q U V).lowerLift ≫ P.aug =
      V.aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op) :=
  ⟨(mappingConeInputLiftData P q U V).upper_augmentation,
    (mappingConeInputLiftData P q U V).lower_augmentation⟩

variable [P.bicomplex.HasTotal (.down ℤ)]
  [((𝟭 C).op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]

/-- The non-single mapping-cone input uses constructed lifts for every filtration cut. -/
theorem generalInputFiltrationClient (n p : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [((𝟭 C).op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [((𝟭 C).op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso (𝟭 C) P (-1) n).hom).obj
        (coefficientProductTailFiltration (𝟭 C) P n p) =
      (𝟭 C).canonicalCochainUpperFiltration A n p :=
  constructed_productTailFiltration_eq_canonical (𝟭 C) P (-1) n p U V

end ConstructedGeneralTruncationLiftTests
