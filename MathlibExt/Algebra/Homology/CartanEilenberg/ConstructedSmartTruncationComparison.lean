/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntStrictComparisonLift
public import MathlibExt.Algebra.Homology.CartanEilenberg.ProductTailCanonicalFiltrationComparison

/-!
# Constructed CE lifts of the actual smart-truncation maps

Given CE resolution records of an input and its actual smart upper and lower
truncations, the strict comparison construction produces the bicomplex maps
of their literal inclusion and projection. It proves their original
augmentation equations from the native projective CE row data.

These maps discharge the comparison-lift premise of the independent CE
product-tail versus canonical hypercohomology filtration theorem. Resolution
records and their actual totals remain explicit; no filtration equality,
comparison map or output isomorphism is supplied.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A : CochainComplex C ℤ}

/-- Construct the actual upper and lower CE comparison maps for any input complex. -/
def constructedSmartTruncationLiftData
    (P : InjectiveCartanEilenbergResolutionInt A) (q : ℤ)
    (U : InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    SmartTruncationLiftData P q where
  upper := U
  lower := V
  upperLift := CategoryTheory.CartanEilenbergResolutionInt.strictComparisonLift P U
    ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op)
  lowerLift := CategoryTheory.CartanEilenbergResolutionInt.strictComparisonLift V P
    ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op)
  upper_augmentation :=
    CategoryTheory.CartanEilenbergResolutionInt.strictComparisonLift_augmentation P U
      ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op)
  lower_augmentation :=
    CategoryTheory.CartanEilenbergResolutionInt.strictComparisonLift_augmentation V P
      ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op)

section Coefficients

variable [EnoughInjectives C] [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Cᵒᵖ]
  [∀ n : ℤ, HasColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) Dᵒᵖ]
  [∀ n : ℤ, PreservesColimitsOfShape
    (Discrete (TotalFiber (.down ℤ) (.down ℤ) (.down ℤ) n)) F.op]

/-- The independent CE product-tail filtration agrees with the canonical
smart-truncation filtration, using the constructed actual CE comparison maps. -/
theorem constructed_productTailFiltration_eq_canonical
    (P : InjectiveCartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    (b n p : ℤ) [A.IsStrictlyGE b]
    (U : InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) = F.canonicalCochainUpperFiltration A n p :=
  productTailFiltration_eq_canonical F P b n p (constructedSmartTruncationLiftData P (n - p) U V)

/-- The same actual constructed lifts identify the original P1 bounded-to-total filtration. -/
theorem constructed_productTailFiltration_eq_bounded_canonical
    (P : InjectiveCartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    (b n p : ℤ) [A.IsStrictlyGE b]
    (U : InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (mappedProductTotalCanonicalCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) =
      F.boundedModelCanonicalFiltration (Functor.boundedComplexDerivedPlus A b) n p :=
  productTailFiltration_eq_bounded_canonical F P b n p (constructedSmartTruncationLiftData P (n - p) U V)

end Coefficients

end CochainComplex.InjectiveCartanEilenbergResolutionInt
