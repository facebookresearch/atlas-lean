/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SingletonSmartTruncationComparison
public import MathlibExtTest.Algebra.Homology.CartanEilenberg.ProductTailCanonicalFiltrationComparisonTests

/-!
# Constructed CE truncation lifts for the rational singleton

These clients supply the original CE resolution records of the rational
singleton and its actual smart truncations. The native projective column
comparisons construct the bicomplex maps and augmentation squares. Neither
a comparison lift nor a filtration agreement is a client premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w wG

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.InjectiveCartanEilenbergResolutionInt

namespace ConstructedSingletonTruncationLiftTests

abbrev C := ModuleCat ℚ
abbrev A := ProductTailCanonicalFiltrationComparisonTests.A

variable [HasDerivedCategory.{w} C] [IsGrothendieckAbelian.{wG} C]
  (P : CochainComplex.InjectiveCartanEilenbergResolutionInt A)

/-- The actual original singleton support, used by the CE column-zero field. -/
theorem rationalSingletonSupport (q : ℤ) (hq : q ≠ 0) : IsZero (A.X q) :=
  HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (ModuleCat.of ℚ ℚ) q hq

/-- The two actual smart-truncation comparison maps are constructed from their CE models. -/
def rationalConstructedLiftData (q : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    SmartTruncationLiftData P q :=
  singletonSmartTruncationLiftData P 0 q rationalSingletonSupport U V

/-- The constructed upper map has the literal original cochain-inclusion augmentation square. -/
theorem rationalUpperMapClient (q : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    colZeroMap (rationalConstructedLiftData P q U V).upperLift ≫ U.aug =
      P.aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op :=
  (rationalConstructedLiftData P q U V).upper_augmentation

/-- The constructed lower map has the literal original cochain-projection augmentation square. -/
theorem rationalLowerMapClient (q : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    colZeroMap (rationalConstructedLiftData P q U V).lowerLift ≫ P.aug =
      V.aug ≫ (HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op :=
  (rationalConstructedLiftData P q U V).lower_augmentation

variable [P.bicomplex.HasTotal (.down ℤ)]
  [((𝟭 C).op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]

/-- At every cut, the actual constructed CE maps prove filtration agreement for this singleton. -/
theorem rationalConstructedFiltrationClient (n p : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [((𝟭 C).op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [((𝟭 C).op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso (𝟭 C) P 0 n).hom).obj
        (coefficientProductTailFiltration (𝟭 C) P n p) =
      (𝟭 C).canonicalCochainUpperFiltration A n p :=
  singleton_productTailFiltration_eq_canonical (𝟭 C) P 0 0 n p rationalSingletonSupport U V

/-- The original bounded-to-total chart reads the same constructed comparison. -/
theorem rationalConstructedBoundedChartClient (n p : ℤ)
    (U : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : CochainComplex.InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [((𝟭 C).op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [((𝟭 C).op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (mappedProductTotalCanonicalCohomologyIso (𝟭 C) P 0 n).hom).obj
        (coefficientProductTailFiltration (𝟭 C) P n p) =
      (𝟭 C).boundedModelCanonicalFiltration (Functor.boundedComplexDerivedPlus A 0) n p :=
  singleton_productTailFiltration_eq_bounded_canonical (𝟭 C) P 0 0 n p rationalSingletonSupport U V

end ConstructedSingletonTruncationLiftTests
