/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.ProductTailCanonicalFiltrationComparison
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.SingleHomology

/-!
# Supplied CE models of a rational singleton

The rational coefficient module in degree zero gives a nonzero total
cohomology object for every supplied normalized injective CE model. The
independent CE product-tail filtration has the full degree-zero cohomology
at cut zero and zero at cut one. The actual augmentation/model comparison
carries those same cuts to the canonical smart-truncation filtration.

The final client uses supplied CE lifts of the literal smart-truncation
maps to invoke the general comparison at any cut. Its only comparison
inputs are the two original CE resolution records, bicomplex maps and
augmentation equations; no filtration equality or output isomorphism is
accepted as a client premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w wG

open CategoryTheory CategoryTheory.Limits HomologicalComplex HomologicalComplex₂
open CochainComplex.InjectiveCartanEilenbergResolutionInt

namespace ProductTailCanonicalFiltrationComparisonTests

abbrev C := ModuleCat ℚ

/-- The nonzero rational coefficient module in cochain degree zero. -/
abbrev A : CochainComplex C ℤ :=
  (HomologicalComplex.single C (.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

variable [HasDerivedCategory.{w} C] [IsGrothendieckAbelian.{wG} C]
  (P : CochainComplex.InjectiveCartanEilenbergResolutionInt A)
  [P.bicomplex.HasTotal (.down ℤ)]
  [((𝟭 C).op.mapBicomplexInt P.bicomplex).HasTotal (.down ℤ)]

local notation "F" => (𝟭 C)
local notation "K" => Functor.boundedComplexDerivedPlus A 0

/-- The actual mapped CE augmentation is a quasi-isomorphism for the identity coefficient functor. -/
theorem rationalMappedAugmentation_quasiIso : QuasiIso (P.mappedProductTotalAugmentation F) := by
  letI : QuasiIso P.productTotalAugmentation :=
    P.productTotalAugmentation_quasiIso_of_isStrictlyGE 0
  haveI : QuasiIso ((F.mapHomologicalComplex (.up ℤ)).map P.productTotalAugmentation) := by
    change QuasiIso P.productTotalAugmentation
    infer_instance
  rw [← productTotalCoefficientIso_augmentation F P]
  infer_instance

/-- The actual augmentation reads degree-zero CE cohomology as the rational coefficient module. -/
def rationalCEHomologyIso : (F.rightMappedTotalInt A P).homology 0 ≅ ModuleCat.of ℚ ℚ := by
  letI := rationalMappedAugmentation_quasiIso P
  exact (asIso (homologyMap (P.mappedProductTotalAugmentation F) 0)).symm ≪≫
    HomologicalComplex.singleObjHomologySelfIso (.up ℤ) 0 (ModuleCat.of ℚ ℚ)

/-- The total cohomology is nonzero, derived from the genuine augmentation rather than assumed. -/
theorem rationalCEHomology_nonzero : ¬ IsZero ((F.rightMappedTotalInt A P).homology 0) := by
  intro hz
  have hQ : IsZero (ModuleCat.of ℚ ℚ) := (rationalCEHomologyIso P).isZero_iff.1 hz
  letI := ModuleCat.subsingleton_of_isZero hQ
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The independent CE filtration at zero is the full nonzero total cohomology. -/
theorem rationalCECutZeroClient : coefficientProductTailFiltration F P 0 0 = ⊤ :=
  coefficientProductTailFiltration_nonpositive F P 0 0 (le_refl 0)

/-- The independent CE filtration at one is zero by the actual column support. -/
theorem rationalCECutOneClient : coefficientProductTailFiltration F P 0 1 = ⊥ :=
  coefficientProductTailFiltration_upperEndpoint F P 0 0 1 (by omega)

/-- The canonical filtration has the same full degree-zero cut. -/
theorem rationalCanonicalCutZeroClient : F.canonicalCochainUpperFiltration A 0 0 = ⊤ := by
  rw [F.canonicalCochainUpperFiltration_eq_bounded_transport A 0 0 0,
    F.boundedModelCanonicalFiltration_eq_map,
    F.rightDerivedFunctorPlusFiltration_zero]
  simp only [Subobject.map_top, Subobject.mk_eq_top_of_isIso]

/-- The canonical cut one is zero through the literal bounded-to-total chart. -/
theorem rationalCanonicalCutOneClient : F.canonicalCochainUpperFiltration A 0 1 = ⊥ := by
  have hz : F.rightDerivedFunctorPlusFiltration K 0 1 = ⊥ := by
    simpa using F.rightDerivedFunctorPlusFiltration_upperEndpoint K 0 0
  rw [F.canonicalCochainUpperFiltration_eq_bounded_transport A 0 0 1,
    F.boundedModelCanonicalFiltration_eq_map, hz, Subobject.map_bot, Subobject.map_bot]

/-- Both actual CE cuts are transported to the actual canonical cuts by the model comparison. -/
theorem rationalTwoCutComparisonClient :
    ((Subobject.map (productTotalCanonicalCochainCohomologyIso F P 0 0).hom).obj
        (coefficientProductTailFiltration F P 0 0) = F.canonicalCochainUpperFiltration A 0 0) ∧
    ((Subobject.map (productTotalCanonicalCochainCohomologyIso F P 0 0).hom).obj
        (coefficientProductTailFiltration F P 0 1) = F.canonicalCochainUpperFiltration A 0 1) := by
  constructor
  · rw [rationalCECutZeroClient P, rationalCanonicalCutZeroClient]
    simp only [Subobject.map_top, Subobject.mk_eq_top_of_isIso]
  · rw [rationalCECutOneClient P, rationalCanonicalCutOneClient, Subobject.map_bot]

/-- A cut's full comparison uses actual supplied CE truncation lifts and their augmentation equations. -/
theorem rationalSuppliedCutComparisonClient (n p : ℤ)
    (L : SmartTruncationLiftData P (n - p))
    [L.upper.bicomplex.HasTotal (.down ℤ)] [L.lower.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt L.upper.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt L.lower.bicomplex).HasTotal (.down ℤ)] :
    (Subobject.map (productTotalCanonicalCochainCohomologyIso F P 0 n).hom).obj
        (coefficientProductTailFiltration F P n p) = F.canonicalCochainUpperFiltration A n p :=
  productTailFiltration_eq_canonical F P 0 n p L

/-- The supplied cut's comparison retains the actual inclusion into canonical total cohomology. -/
theorem rationalSuppliedCutMapClient (n p : ℤ)
    (L : SmartTruncationLiftData P (n - p))
    [L.upper.bicomplex.HasTotal (.down ℤ)] [L.lower.bicomplex.HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt L.upper.bicomplex).HasTotal (.down ℤ)]
    [(F.op.mapBicomplexInt L.lower.bicomplex).HasTotal (.down ℤ)] :
    (productTailCanonicalFiltrationIso F P 0 n p L).hom ≫
        (F.canonicalCochainUpperFiltration A n p).arrow =
      (coefficientProductTailFiltration F P n p).arrow ≫
        (productTotalCanonicalCochainCohomologyIso F P 0 n).hom :=
  productTailCanonicalFiltrationIso_arrow F P 0 n p L

end ProductTailCanonicalFiltrationComparisonTests
