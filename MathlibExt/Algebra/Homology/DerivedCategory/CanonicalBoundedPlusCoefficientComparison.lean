/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.DerivedCategory.CanonicalBoundedVerticalTruncation
public import MathlibExt.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlusTotalComparison

/-!
# Actual bounded derived comparisons under a coefficient isomorphism

A natural isomorphism between the original coefficient functors acts on
their actual bounded injective-model complexes. The native homology
functor maps that isomorphism, and the existing bounded-model comparison
then lands in the native bounded right-derived functor. The source is the
literal canonical total right-derived object of the original complex.

The comparison is constructed from these maps, rather than supplied as a
model agreement. Naturality uses the actual bounded-model comparison
maps, and its unit equation retains both the coefficient-complex map and
the native bounded derived unit. No projectivity is required.
-/

@[expose] public noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.Functor

universe uC vC wC wG uD vD wD

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [IsGrothendieckAbelian.{wG} C] [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  (F G : C ⥤ D) [F.Additive] [G.Additive]
  [PreservesFiniteLimits F] [PreservesFiniteLimits G] (e : F ≅ G)

local notation "Fc" => F.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "Gc" => G.mapHomologicalComplex (ComplexShape.up ℤ)
local notation "RF" => HomotopyCategory.KInjectiveResolution.totalRightDerived C
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
local notation "H" => DerivedCategory.homologyFunctor D
local notation "HP" => DerivedCategory.Plus.homologyFunctor D
local notation "HC" => HomologicalComplex.homologyFunctor D (ComplexShape.up ℤ)

private theorem coefficientModelHomology_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (n : ℤ) :
    homologyMap (Fc.map f) n ≫ ((HC n).mapIso
        ((e.mapHomologicalComplex (ComplexShape.up ℤ)).app L)).hom =
      ((HC n).mapIso ((e.mapHomologicalComplex (ComplexShape.up ℤ)).app K)).hom ≫
        homologyMap (Gc.map f) n := by
  have h := congrArg (fun g => homologyMap g n)
    (e.hom.mapHomologicalComplex_naturality f)
  simp only [homologyMap_comp] at h
  exact h

/-- The actual coefficient-model isomorphism joins canonical total cohomology
to the native bounded right-derived functor of the isomorphic coefficient functor. -/
def canonicalBoundedToPlusCoefficientIso
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (H n).obj (RF.obj (DerivedCategory.Q.obj K)) ≅
      (HP n).obj (G.rightDerivedFunctorPlus.obj (boundedComplexDerivedPlus K b)) :=
  (canonicalBoundedCoefficientHomologyIso F K b n).symm ≪≫
    (HC n).mapIso ((e.mapHomologicalComplex (ComplexShape.up ℤ)).app
      (CochainComplex.nativeBoundedInjectiveModel K b)) ≪≫
    rightDerivedFunctorPlusBoundedModelCohomologyIso G K b n

/-- This is a naturality square of the actual derived images of the original complex map. -/
theorem canonicalBoundedToPlusCoefficientIso_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    (H n).map (RF.map (DerivedCategory.Q.map f)) ≫
        (canonicalBoundedToPlusCoefficientIso F G e L c n).hom =
      (canonicalBoundedToPlusCoefficientIso F G e K b n).hom ≫
        (HP n).map (G.rightDerivedFunctorPlus.map (boundedComplexDerivedPlusMap f b c)) := by
  apply (cancel_epi (canonicalBoundedCoefficientHomologyIso F K b n).hom).mp
  simp only [canonicalBoundedToPlusCoefficientIso, Iso.trans_hom, Iso.symm_hom]
  rw [← Category.assoc, ← canonicalBoundedCoefficientHomologyIso_naturality]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, coefficientModelHomology_naturality,
    Category.assoc, rightDerivedFunctorPlusBoundedModelCohomologyIso_naturality]

/-- The comparison retains the actual coefficient-complex map and the bounded derived unit. -/
theorem canonicalBoundedToPlusCoefficientIso_unit
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    canonicalCochainCohomologyUnit F K n ≫
        (canonicalBoundedToPlusCoefficientIso F G e K b n).hom =
      homologyMap ((e.hom.mapHomologicalComplex (ComplexShape.up ℤ)).app K) n ≫
        rightDerivedFunctorPlusBoundedComplexCohomologyUnit G K b n := by
  rw [← canonicalBoundedCoefficientHomologyIso_unit F K b n]
  simp only [canonicalBoundedToPlusCoefficientIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [← Category.assoc, coefficientModelHomology_naturality, Category.assoc]
  rfl

/-- For a native bounded cochain object, the right side is its literal native homotopy-derived unit. -/
theorem canonicalBoundedToPlusCoefficientIso_native_unit
    (K : CochainComplex.Plus C) (b n : ℤ) [K.obj.IsGE b] :
    canonicalCochainCohomologyUnit F K.obj n ≫
        (canonicalBoundedToPlusCoefficientIso F G e K.obj b n).hom =
      homologyMap ((e.hom.mapHomologicalComplex (ComplexShape.up ℤ)).app K.obj) n ≫
        rightDerivedFunctorPlusNativeCohomologyUnit G K n := by
  rw [canonicalBoundedToPlusCoefficientIso_unit,
    rightDerivedFunctorPlusBoundedComplexCohomologyUnit_eq_native]

/-- The vertical map transported to the bounded target remains the same actual canonical map. -/
def boundedPlusCoefficientVerticalMap
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (HP n).obj (G.rightDerivedFunctorPlus.obj (boundedComplexDerivedPlus K b)) ⟶
      F.obj (K.homology n) :=
  (canonicalBoundedToPlusCoefficientIso F G e K b n).inv ≫
    canonicalBoundedVerticalTruncationMap F K b n

theorem boundedPlusCoefficientVerticalMap_transport
    (K : CochainComplex C ℤ) (b n : ℤ) [K.IsGE b] :
    (canonicalBoundedToPlusCoefficientIso F G e K b n).hom ≫
        boundedPlusCoefficientVerticalMap F G e K b n =
      canonicalBoundedVerticalTruncationMap F K b n := by
  simp only [boundedPlusCoefficientVerticalMap, Iso.hom_inv_id_assoc]

/-- Changing the true lower bound gives the actual derived input identification and the same map. -/
theorem boundedPlusCoefficientVerticalMap_naturality
    {K L : CochainComplex C ℤ} (f : K ⟶ L) (b c n : ℤ) [K.IsGE b] [L.IsGE c] :
    (HP n).map (G.rightDerivedFunctorPlus.map (boundedComplexDerivedPlusMap f b c)) ≫
        boundedPlusCoefficientVerticalMap F G e L c n =
      boundedPlusCoefficientVerticalMap F G e K b n ≫ F.map (homologyMap f n) := by
  apply (cancel_epi (canonicalBoundedToPlusCoefficientIso F G e K b n).hom).mp
  rw [← Category.assoc, ← canonicalBoundedToPlusCoefficientIso_naturality,
    Category.assoc, boundedPlusCoefficientVerticalMap_transport,
    ← Category.assoc, boundedPlusCoefficientVerticalMap_transport]
  exact canonicalBoundedVerticalTruncationMap_naturality F f b c n

end CategoryTheory.Functor
