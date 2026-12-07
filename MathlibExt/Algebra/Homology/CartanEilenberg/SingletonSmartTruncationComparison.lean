/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.IntNativeColumnComparison
public import MathlibExt.Algebra.Homology.CartanEilenberg.ProductTailCanonicalFiltrationComparison

/-!
# Constructed CE smart-truncation lifts for a singly supported input

An input supported in one original cochain degree has upper and lower smart
truncations supported in that same degree. The source CE records therefore
have only one possibly nonzero original column. Native projective-resolution
comparisons on that column assemble into strict bicomplex maps, with the
literal augmentation equations of the smart-truncation inclusion and projection.

This constructs the two maps required by the product-tail/canonical-filtration
comparison for every cut of a singly supported input. The CE models themselves
remain supplied resolution records; no comparison maps or outcome isomorphisms
are supplied. For an arbitrary complex, horizontal strictification of the
columnwise projective comparisons remains a separate construction.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC wC wG uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂

namespace CochainComplex.InjectiveCartanEilenbergResolutionInt

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {A : CochainComplex C ℤ}

/-- Upper smart truncation retains the same single original-degree support. -/
theorem singleton_support_truncLE (q₀ q : ℤ)
    (hA : ∀ i : ℤ, i ≠ q₀ → IsZero (A.X i)) :
    ∀ i : ℤ, i ≠ q₀ → IsZero ((A.truncLE q).X i) := by
  intro i hi
  exact IsZero.of_mono ((A.ιTruncLE q).f i) (hA i hi)

/-- Lower smart truncation retains the same single original-degree support. -/
theorem singleton_support_truncGE (q₀ q : ℤ)
    (hA : ∀ i : ℤ, i ≠ q₀ → IsZero (A.X i)) :
    ∀ i : ℤ, i ≠ q₀ → IsZero ((A.truncGE q).X i) := by
  intro i hi
  exact IsZero.of_epi ((A.πTruncGE q).f i) (hA i hi)

/-- Construct both strict CE bicomplex comparison maps of the actual smart truncations. -/
def singletonSmartTruncationLiftData
    (P : InjectiveCartanEilenbergResolutionInt A) (q₀ q : ℤ)
    (hA : ∀ i : ℤ, i ≠ q₀ → IsZero (A.X i))
    (U : InjectiveCartanEilenbergResolutionInt (A.truncLE q))
    (V : InjectiveCartanEilenbergResolutionInt (A.truncGE (q + 1))) :
    SmartTruncationLiftData P q where
  upper := U
  lower := V
  upperLift := CategoryTheory.CartanEilenbergResolutionInt.singletonBicomplexComparison P U
    ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op) q₀
    (fun i hi => (hA i hi).op)
    (fun i hi => (singleton_support_truncLE q₀ q hA i hi).op)
  lowerLift := CategoryTheory.CartanEilenbergResolutionInt.singletonBicomplexComparison V P
    ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op) q₀
    (fun i hi => (singleton_support_truncGE q₀ (q + 1) hA i hi).op)
    (fun i hi => (hA i hi).op)
  upper_augmentation :=
    CategoryTheory.CartanEilenbergResolutionInt.singletonBicomplexComparison_augmentation P U
      ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.ιTruncLE q).op) q₀
      (fun i hi => (hA i hi).op)
      (fun i hi => (singleton_support_truncLE q₀ q hA i hi).op)
  lower_augmentation :=
    CategoryTheory.CartanEilenbergResolutionInt.singletonBicomplexComparison_augmentation V P
      ((HomologicalComplex.opFunctor C (.up ℤ)).map (A.πTruncGE (q + 1)).op) q₀
      (fun i hi => (singleton_support_truncGE q₀ (q + 1) hA i hi).op)
      (fun i hi => (hA i hi).op)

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

/-- The independent CE filtration agrees with the canonical filtration for a
singly supported input, using the constructed truncation maps rather than supplied lifts. -/
theorem singleton_productTailFiltration_eq_canonical
    (P : InjectiveCartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    (b q₀ n p : ℤ) [A.IsStrictlyGE b]
    (hA : ∀ i : ℤ, i ≠ q₀ → IsZero (A.X i))
    (U : InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) = F.canonicalCochainUpperFiltration A n p :=
  productTailFiltration_eq_canonical F P b n p
    (singletonSmartTruncationLiftData P q₀ (n - p) hA U V)

/-- The same constructed maps give the comparison in the original P1 bounded-to-total chart. -/
theorem singleton_productTailFiltration_eq_bounded_canonical
    (P : InjectiveCartanEilenbergResolutionInt A)
    [P.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]
    (b q₀ n p : ℤ) [A.IsStrictlyGE b]
    (hA : ∀ i : ℤ, i ≠ q₀ → IsZero (A.X i))
    (U : InjectiveCartanEilenbergResolutionInt (A.truncLE (n - p)))
    (V : InjectiveCartanEilenbergResolutionInt (A.truncGE (n - p + 1)))
    [U.bicomplex.HasTotal (.down ℤ)] [V.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt U.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt V.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (mappedProductTotalCanonicalCohomologyIso F P b n).hom).obj
        (coefficientProductTailFiltration F P n p) =
      F.boundedModelCanonicalFiltration (Functor.boundedComplexDerivedPlus A b) n p :=
  productTailFiltration_eq_bounded_canonical F P b n p
    (singletonSmartTruncationLiftData P q₀ (n - p) hA U V)

end Coefficients

end CochainComplex.InjectiveCartanEilenbergResolutionInt
