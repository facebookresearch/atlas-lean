/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.BoundedModelQuasiIsoCanonicalTransport
public import MathlibExt.Algebra.Homology.DerivedCategory.BoundedModelQuasiIsoLimitTransport
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.Algebra.Homology.HomotopyCategory.MappingCone

/-!
# A proper quasi-isomorphism client for bounded hypercohomology transport

Let `K` be the rational module in degree zero. The inclusion
`K ⟶ K ⊞ Cone(id K)` is a homotopy equivalence: the additional cone has the
contracting homotopy given by its left inclusion. This is a proper
quasi-isomorphism, since the cone has a nonzero term and its biproduct inclusion
cannot be an isomorphism of complexes.

The clients use that inclusion and its constructed homotopy equivalence to
test the complete spectral-sequence round trip, page components, the
restriction-kernel and canonical filtrations, the infinity-to-graded chart,
and the actual horizontal and vertical edges. The coefficient transformation
is doubling of the identity functor. The Grothendieck and derived-category
worlds needed by the total comparison remain explicit in the declarations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w wG

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace BoundedModelQuasiIsoTransportTests

abbrev RationalModules := ModuleCat ℚ

/-- The rational coefficient module placed in degree zero. -/
abbrev rationalSingle : CochainComplex RationalModules ℤ :=
  (HomologicalComplex.single RationalModules (.up ℤ) 0).obj (ModuleCat.of ℚ ℚ)

/-- The contractible cone that is added to the degree-zero complex. -/
abbrev rationalCone : CochainComplex RationalModules ℤ :=
  CochainComplex.mappingCone (𝟙 rationalSingle)

/-- The enlarged complex has the original cohomology and two additional cone terms. -/
abbrev rationalEnlarged : CochainComplex RationalModules ℤ := rationalSingle ⊞ rationalCone

/-- The actual cochain inclusion of the original complex. -/
abbrev rationalInclusion : rationalSingle ⟶ rationalEnlarged := biprod.inl

/-- The cone's left inclusion supplies its contracting homotopy. -/
def rationalConeContracting : Homotopy (𝟙 rationalCone) 0 :=
  CochainComplex.mappingCone.descHomotopy (𝟙 rationalSingle) (𝟙 rationalCone) 0
    (0 : CochainComplex.HomComplex.Cochain rationalSingle rationalCone (-2))
    (CochainComplex.mappingCone.inl (𝟙 rationalSingle)) (by simp) (by simp)

/-- The inclusion is a homotopy equivalence with the first biproduct projection as inverse. -/
def rationalInclusionHomotopyEquiv : HomotopyEquiv rationalSingle rationalEnlarged where
  hom := rationalInclusion
  inv := biprod.fst
  homotopyHomInvId := Homotopy.ofEq (by simp)
  homotopyInvHomId := by
    have h : Homotopy
        ((biprod.snd : rationalEnlarged ⟶ rationalCone) ≫ biprod.inr) 0 := by
      simpa only [Category.id_comp, Category.comp_id, Category.zero_comp,
        Category.comp_zero] using
        (rationalConeContracting.compLeft (biprod.snd : rationalEnlarged ⟶ rationalCone)).
          compRight (biprod.inr : rationalCone ⟶ rationalEnlarged)
    simpa only [biprod.total, add_zero] using
      ((Homotopy.refl ((biprod.fst : rationalEnlarged ⟶ rationalSingle) ≫ biprod.inl)).
        add h).symm

/-- This specified inclusion is a quasi-isomorphism, by the constructed homotopy equivalence. -/
instance rationalInclusion_quasiIso : QuasiIso rationalInclusion :=
  HomologicalComplex.homotopyEquivalences_le_quasiIso _ _ _
    rationalInclusionHomotopyEquiv.homotopyEquivalences_hom

/-- The enlarged model retains the true cohomological lower bound of its source. -/
instance rationalEnlarged_isGE : rationalEnlarged.IsGE 0 :=
  (HomologicalComplex.isSupported_iff_of_quasiIso rationalInclusion
    (ComplexShape.embeddingUpIntGE 0)).1 inferInstance

/-- The added cone is nonzero as a complex, although it is contractible. -/
theorem rationalCone_not_isZero : ¬ IsZero rationalCone := by
  intro h
  have hterm : IsZero (rationalCone.X 0) :=
    (HomologicalComplex.eval RationalModules (.up ℤ) 0).map_isZero h
  have hsingle : IsZero (rationalSingle.X 0) :=
    ((CochainComplex.mappingCone.isZero_X_iff (𝟙 rationalSingle) 0).1 hterm).2
  have hmodule : IsZero (ModuleCat.of ℚ ℚ) :=
    (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of ℚ ℚ)).
      isZero_iff.1 hsingle
  letI := ModuleCat.subsingleton_of_isZero hmodule
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The inclusion is not an isomorphism of complexes: otherwise its complementary cone is zero. -/
theorem rationalInclusion_not_isIso : ¬ IsIso rationalInclusion := by
  intro h
  letI := h
  have hsnd : (biprod.snd : rationalEnlarged ⟶ rationalCone) = 0 := by
    apply (cancel_epi rationalInclusion).1
    simp
  have hid : (𝟙 rationalCone) = 0 := by
    calc
      𝟙 rationalCone = (biprod.inr : rationalCone ⟶ rationalEnlarged) ≫ biprod.snd :=
        biprod.inr_snd.symm
      _ = 0 := by rw [hsnd, Category.comp_zero]
  exact rationalCone_not_isZero ((IsZero.iff_id_eq_zero rationalCone).2 hid)

/-- A concrete proper quasi-isomorphism is provided rather than assumed. -/
theorem properQuasiIsoClient : QuasiIso rationalInclusion ∧ ¬ IsIso rationalInclusion :=
  ⟨inferInstance, rationalInclusion_not_isIso⟩

/-- The homotopic retraction projector is also a genuinely nonidentity cochain map. -/
theorem rationalProjector_ne_id :
    (biprod.fst : rationalEnlarged ⟶ rationalSingle) ≫ rationalInclusion ≠
      𝟙 rationalEnlarged := by
  intro h
  let e : rationalSingle ≅ rationalEnlarged :=
    { hom := rationalInclusion
      inv := biprod.fst
      hom_inv_id := by simp
      inv_hom_id := h }
  haveI : IsIso rationalInclusion := e.isIso_hom
  exact rationalInclusion_not_isIso inferInstance

variable [HasDerivedCategory.{w} RationalModules] [IsGrothendieckAbelian.{wG} RationalModules]

/-- The derived model isomorphism is localization of the proper cochain inclusion. -/
abbrev rationalDerivedIso :
    Functor.boundedComplexDerivedPlus rationalSingle 0 ≅
      Functor.boundedComplexDerivedPlus rationalEnlarged 0 :=
  Functor.boundedComplexQuasiIso rationalInclusion 0 0

local notation "F" => (𝟭 RationalModules)
local notation "K" => Functor.boundedComplexDerivedPlus rationalSingle 0
local notation "L" => Functor.boundedComplexDerivedPlus rationalEnlarged 0

/-- The entire spectral sequence makes a round trip for this proper quasi-isomorphism. -/
theorem sequenceRoundTripClient :
    F.rightDerivedFunctorPlusSpectralSequenceMap rationalDerivedIso.hom ≫
        F.rightDerivedFunctorPlusSpectralSequenceMap rationalDerivedIso.inv =
      𝟙 (F.rightDerivedFunctorPlusSpectralSequence K) :=
  F.boundedModelSpectralSequenceMap_hom_inv rationalDerivedIso

/-- Every page component makes the same round trip for the original quasi-isomorphism. -/
theorem pageRoundTripClient (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (F.rightDerivedFunctorPlusSpectralSequencePageMap rationalDerivedIso.hom r hr).f (p, q) ≫
        (F.rightDerivedFunctorPlusSpectralSequencePageMap rationalDerivedIso.inv r hr).f (p, q) =
      𝟙 (((F.rightDerivedFunctorPlusSpectralSequence K).page r hr).X (p, q)) :=
  F.boundedModelPageComponent_hom_inv rationalDerivedIso r hr p q

/-- The nonidentity retraction projector and the identity induce equal page maps by their homotopy. -/
theorem homotopicProjectorClient (r : ℤ) (hr : 2 ≤ r) :
    F.rightDerivedFunctorPlusSpectralSequencePageMap
        (Functor.boundedComplexDerivedPlusMap
          ((biprod.fst : rationalEnlarged ⟶ rationalSingle) ≫ rationalInclusion) 0 0) r hr =
      F.rightDerivedFunctorPlusSpectralSequencePageMap
        (Functor.boundedComplexDerivedPlusMap (𝟙 rationalEnlarged) 0 0) r hr :=
  F.boundedComplexPageMap_homotopy_eq rationalInclusionHomotopyEquiv.homotopyInvHomId 0 0 r hr

/-- The actual kernel maps identify the transported filtration subobjects in every degree. -/
theorem filtrationClient (n p : ℤ) :
    (Subobject.map ((DerivedCategory.Plus.homologyFunctor RationalModules n).map
        (F.rightDerivedFunctorPlus.map rationalDerivedIso.hom))).obj
        (F.rightDerivedFunctorPlusFiltration K n p) = F.rightDerivedFunctorPlusFiltration L n p :=
  F.boundedModelFiltration_map_eq rationalDerivedIso n p

/-- The canonical total cohomology map identifies the same filtration subobjects. -/
theorem canonicalFiltrationClient (n p : ℤ) :
    (Subobject.map (F.boundedModelCanonicalCohomologyIso rationalDerivedIso n).hom).obj
        (F.boundedModelCanonicalFiltration K n p) = F.boundedModelCanonicalFiltration L n p :=
  F.boundedModelCanonicalFiltration_map_eq rationalDerivedIso n p

/-- This canonical filtration is the kernel of the actual total smart-truncation restriction. -/
theorem canonicalKernelClient (n p : ℤ) :
    F.boundedModelCanonicalFiltration L n p =
      kernelSubobject (F.boundedModelCanonicalRestriction L n p) :=
  F.boundedModelCanonicalFiltration_eq_kernel L n p

/-- The same proper quasi-isomorphism preserves the literal coefficient unit through the total chart. -/
theorem canonicalUnitClient (n : ℤ) :
    HomologicalComplex.homologyMap ((F.mapHomologicalComplex (.up ℤ)).map rationalInclusion) n ≫
        F.canonicalDerivedCoefficientCohomologyUnit rationalEnlarged n =
      F.canonicalDerivedCoefficientCohomologyUnit rationalSingle n ≫
        (F.boundedModelCanonicalCohomologyIso rationalDerivedIso n).hom :=
  F.boundedComplexQuasiIso_canonicalUnit rationalInclusion 0 0 n

/-- The limiting-page map of this inclusion reads the actual graded filtration map. -/
theorem infinityGradedClient (p q : ℤ) :
    (F.boundedModelInfinityIso rationalDerivedIso 0 p q).hom ≫
        (F.rightDerivedFunctorPlusPageInfinityGradedIso L 0 p q).hom =
      (F.rightDerivedFunctorPlusPageInfinityGradedIso K 0 p q).hom ≫
        (F.boundedModelGradedIso rationalDerivedIso (p + q) p).hom :=
  F.boundedModelInfinityIso_graded rationalDerivedIso 0 p q

/-- The horizontal edge square uses the original localized inclusion. -/
theorem horizontalEdgeClient (n : ℕ) :
    (F.rightDerived n).map ((DerivedCategory.Plus.homologyFunctor RationalModules 0).
        map rationalDerivedIso.hom) ≫ F.canonicalTotalHorizontalEdge n L =
      F.canonicalTotalHorizontalEdge n K ≫
        (F.boundedModelCanonicalCohomologyIso rationalDerivedIso n).hom :=
  F.boundedModelCanonicalHorizontalEdge_transport rationalDerivedIso n

/-- The vertical edge square uses the same total cohomology map. -/
theorem verticalEdgeClient (n : ℤ) :
    (F.boundedModelCanonicalCohomologyIso rationalDerivedIso n).hom ≫
        F.canonicalTotalVerticalEdge n L = F.canonicalTotalVerticalEdge n K ≫
          F.map ((DerivedCategory.Plus.homologyFunctor RationalModules n).map rationalDerivedIso.hom) :=
  F.boundedModelCanonicalVerticalEdge_transport rationalDerivedIso n

/-- A nonzero coefficient transformation, given by doubling each coefficient module. -/
def doubleCoefficients : F ⟶ F := 𝟙 F + 𝟙 F

/-- The proper quasi-isomorphism commutes with this actual coefficient transformation on every page. -/
theorem coefficientPageClient (r : ℤ) (hr : 2 ≤ r) :
    (F.boundedModelPageIso rationalDerivedIso r hr).hom ≫
        doubleCoefficients.boundedModelCoefficientPageMap L r hr =
      doubleCoefficients.boundedModelCoefficientPageMap K r hr ≫
        (F.boundedModelPageIso rationalDerivedIso r hr).hom :=
  doubleCoefficients.boundedModelCoefficientPageIso_square rationalDerivedIso r hr

/-- Coefficients commute with the same isomorphism on the actual graded filtration. -/
theorem coefficientGradedClient (n p : ℤ) :
    (F.boundedModelGradedIso rationalDerivedIso n p).hom ≫
        doubleCoefficients.boundedModelCoefficientGradedMap L n p =
      doubleCoefficients.boundedModelCoefficientGradedMap K n p ≫
        (F.boundedModelGradedIso rationalDerivedIso n p).hom :=
  doubleCoefficients.boundedModelCoefficientGradedIso_square rationalDerivedIso n p

/-- Both directions of the proper model transport commute with doubling on the limiting page. -/
theorem coefficientInfinityClient (p q : ℤ) :
    ((F.boundedModelInfinityIso rationalDerivedIso 0 p q).hom ≫
        doubleCoefficients.boundedModelCoefficientInfinityMap L 0 p q =
      doubleCoefficients.boundedModelCoefficientInfinityMap K 0 p q ≫
        (F.boundedModelInfinityIso rationalDerivedIso 0 p q).hom) ∧
    ((F.boundedModelInfinityIso rationalDerivedIso 0 p q).inv ≫
        doubleCoefficients.boundedModelCoefficientInfinityMap K 0 p q =
      doubleCoefficients.boundedModelCoefficientInfinityMap L 0 p q ≫
        (F.boundedModelInfinityIso rationalDerivedIso 0 p q).inv) :=
  doubleCoefficients.boundedModelCoefficientInfinityIso_squares rationalDerivedIso 0 p q

end BoundedModelQuasiIsoTransportTests
