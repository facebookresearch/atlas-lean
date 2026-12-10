/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.SpectralObject.StepClassToPage
public import MathlibExtTest.Algebra.Homology.DerivedCategory.BoundedSpectralSequenceNegationTests

/-!
# Finite skeletal comparisons for a rational module in degree minus one

The truncation spectral object of the rational singleton in degree minus
one has a finite skeletal strip of width zero. Its endpoint vanishings
come from the singleton's upper and lower cohomological bounds. The full
interval is nonzero, through the single-object shift and degree-zero
right-derived comparisons.

The clients follow the interval class through its cycle lift, the first
page row and the native successor. The associated-graded comparison
commutes with the page map induced by negation and is unchanged when the
finite strip bound is enlarged from zero to one.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe w

open CategoryTheory CategoryTheory.Limits CategoryTheory.ComposableArrows
open CategoryTheory.Abelian.SpectralObject SpectralSequenceDataCore

namespace SkeletalSingletonComparisonTests

abbrev C := BoundedSpectralSequenceNegationTests.C
abbrev V : C := BoundedSpectralSequenceNegationTests.V
abbrev F : C ⥤ C := 𝟭 C

variable [HasDerivedCategory.{w} C]

abbrev K : DerivedCategory.Plus C := (DerivedCategory.Plus.singleFunctor C (-1)).obj V
abbrev Y := F.rightDerivedFunctorPlusSpectralObject K

/-- The lower endpoint vanishes below the actual singleton degree. -/
theorem lowerEndpoint (n i : ℤ) (hi : i ≤ -1) :
    IsZero ((Y.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt))))) := by
  have hz : IsZero ((DerivedCategory.Plus.TStructure.t.eTruncLT.obj
      (i : EInt)).obj K) :=
    DerivedCategory.Plus.TStructure.t.isZero_eTruncLT_obj_obj K (-1) (i : EInt)
      (by simpa using hi)
  rw [F.rightDerivedFunctorPlusSpectralObject_H_obj]
  exact (DerivedCategory.Plus.homologyFunctor C n).map_isZero
    (F.rightDerivedFunctorPlus.map_isZero
      ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj (⊥ : EInt)).map_isZero hz))

/-- The upper endpoint vanishes above the actual singleton degree. -/
theorem upperEndpoint (n i : ℤ) (hi : 0 ≤ i) :
    IsZero ((Y.H n).obj (mk₁ (homOfLE (le_top : (i : EInt) ≤ (⊤ : EInt))))) := by
  have hz : IsZero ((DerivedCategory.Plus.TStructure.t.eTruncGE.obj
      (i : EInt)).obj K) :=
    DerivedCategory.Plus.TStructure.t.isZero_eTruncGE_obj_obj K (-1) (i : EInt)
      (by simp; omega)
  rw [F.rightDerivedFunctorPlusSpectralObject_H_obj]
  exact (DerivedCategory.Plus.homologyFunctor C n).map_isZero
    (F.rightDerivedFunctorPlus.map_isZero hz)

/-- The same object also supplies every lower endpoint for the enlarged strip. -/
theorem lowerEndpointOne (n i : ℤ) (hi : i ≤ -(1 : ℤ) - 1) :
    IsZero ((Y.H n).obj (mk₁ (homOfLE (bot_le : (⊥ : EInt) ≤ (i : EInt))))) :=
  lowerEndpoint n i (by omega)

/-- The full interval is the rational module, by shift and ordinary-derived comparison. -/
def abutmentIso : Y.stableIntervalAbutment (-1) ≅ V :=
  F.rightDerivedFunctorPlusSpectralObjectTotalIso K (-1) ≪≫
    (DerivedCategory.Plus.singleFunctorCompHomologyFunctorShiftIso F 0 (-1)).app V ≪≫
      BoundedSpectralSequenceNegationTests.totalZeroCohomologyIso

/-- This finite-strip example has nonzero abutment. -/
theorem nonzeroAbutmentClient : ¬ IsZero (Y.stableIntervalAbutment (-1)) := by
  intro h
  have hV : IsZero V := abutmentIso.isZero_iff.1 h
  letI := ModuleCat.subsingleton_of_isZero hV
  exact zero_ne_one (Subsingleton.elim (0 : ℚ) 1)

/-- The input negation induces a nonidentity map on the full interval. -/
theorem negationNonidentityClient :
    (DerivedCategory.Plus.homologyFunctor C (-1)).map
        (F.rightDerivedFunctorPlus.map (-(𝟙 K))) ≠ 𝟙 _ := by
  simp only [Functor.map_neg, Functor.map_id]
  intro h
  have hV : -(𝟙 V) = 𝟙 V := by
    simpa only [Preadditive.comp_neg, Preadditive.neg_comp, Category.assoc,
      Category.comp_id, Category.id_comp, Iso.inv_hom_id] using
      congrArg (fun f => abutmentIso.inv ≫ f ≫ abutmentIso.hom) h
  have hOne : (-1 : ℚ) = 1 := by
    simpa using congrArg (fun f : V ⟶ V => f (1 : ℚ)) hV
  norm_num at hOne

/-- The actual restriction filtration has full level zero and zero level one. -/
theorem finiteFiltrationEndpointsClient (n : ℤ) :
    Y.skeletalAbutmentFiltration n 0 = ⊤ ∧
      Y.skeletalAbutmentFiltration n 1 = ⊥ := by
  simpa using Y.skeletalAbutmentFiltration_endpoints 0 lowerEndpoint upperEndpoint n

/-- Every differential of this width-zero skeletal sequence vanishes. -/
theorem finiteDifferentialsClient (r : ℤ) (hr : 1 ≤ r) (pq pq' : ℤ × ℤ) :
    ((Y.skeletalSpectralSequence).page r hr).d pq pq' = 0 := by
  exact Y.finiteSkeletalPage_d_eq_zero 0 lowerEndpoint upperEndpoint r hr pq pq'

/-- The original interval class has a genuine cycle lift on every skeletal page. -/
theorem classCycleLiftClient (r : ℤ) (hr : 1 ≤ r) :
    Y.skeletalStepClassToPageCycles r hr 0 (-1) ≫
        ((Y.skeletalSpectralSequence).page r hr).iCycles (0, -1) =
      Y.skeletalStepClassToPage r hr 0 (-1) :=
  Y.skeletalStepClassToPageCycles_i r hr 0 (-1)

/-- The first-page row quotient sends the same class to the second page. -/
theorem firstPageRowClassClient :
    Y.skeletalStepClassToRowCycles 0 (-1) ≫
        ((Y.skeletalSpectralSequence).firstPageRow (-1)).homologyπ 0 ≫
          ((Y.skeletalSpectralSequence).firstPageRowSecondPageIso 0 (-1)).hom =
      Y.skeletalStepClassToPage 2 (by omega) 0 (-1) :=
  Y.skeletalStepClassToRowCycles_homology 0 (-1)

/-- Passing to homology uses the native successor and preserves the lifted class. -/
theorem classSuccessorClient (r : ℤ) (hr : 1 ≤ r) :
    Y.skeletalStepClassToPageCycles r hr 0 (-1) ≫
        ((Y.skeletalSpectralSequence).page r hr).homologyπ (0, -1) ≫
          ((Y.skeletalSpectralSequence).iso r (r + 1) (0, -1) rfl hr).hom =
      Y.skeletalStepClassToPage (r + 1) (by omega) 0 (-1) :=
  Y.skeletalStepClassToPageCycles_homology r hr 0 (-1)

/-- The stabilized successor and associated-graded comparisons use the same native map. -/
theorem successorGradedClient (r : ℤ) (hr : 1 ≤ r) :
    (Y.finiteSkeletalSuccessorIso 0 lowerEndpoint upperEndpoint r hr (0, -1)).hom ≫
        (Y.finiteSkeletalPageGradedIso 0 lowerEndpoint upperEndpoint
          (r + 1) (by omega) 0 (-1)).hom =
      (Y.finiteSkeletalPageGradedIso 0 lowerEndpoint upperEndpoint r hr 0 (-1)).hom :=
  Y.finiteSkeletalSuccessorIso_comp_graded 0 lowerEndpoint upperEndpoint r hr 0 (-1)

/-- Enlarging the strip bound leaves the actual late-page comparison unchanged. -/
theorem enlargedBoundClient (r : ℤ) (hr : 2 ≤ r) (p q : ℤ) :
    (Y.finiteSkeletalPageGradedIso 0 lowerEndpoint upperEndpoint r (by omega) p q).hom =
      (Y.finiteSkeletalPageGradedIso 1 lowerEndpointOne upperEndpoint r hr p q).hom :=
  Y.finiteSkeletalPageGradedIso_eq_of_bounds 0 1 lowerEndpoint lowerEndpointOne
    upperEndpoint r (by omega) hr p q

/-- Negation induces the original page and graded maps in the finite comparison square. -/
theorem negationPageGradedClient (r : ℤ) (hr : 1 ≤ r) (p q : ℤ) :
    ((F.rightDerivedFunctorPlusSpectralObjectFunctor.map (-(𝟙 K))).spectralSequencePageMap
        skeletalPageCore r hr).f (p, q) ≫
        (Y.finiteSkeletalPageGradedIso 0 lowerEndpoint upperEndpoint r hr p q).hom =
      (Y.finiteSkeletalPageGradedIso 0 lowerEndpoint upperEndpoint r hr p q).hom ≫
        (F.rightDerivedFunctorPlusSpectralObjectFunctor.map (-(𝟙 K))).skeletalAbutmentGradedMap
          (p + q) p :=
  (F.rightDerivedFunctorPlusSpectralObjectFunctor.map (-(𝟙 K))).finiteSkeletalPageGradedIso_naturality
    0 lowerEndpoint upperEndpoint lowerEndpoint upperEndpoint r hr p q

end SkeletalSingletonComparisonTests
