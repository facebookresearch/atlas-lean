/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions are adapted from AxiomMath/Stacks,
StacksFrontier/Algebra/Homology/DerivedCategory/KInjective/Locality.lean,
commit ea58435651f8d008abd1b5ec5e534e75a56957bb.
Licensed under the Apache License, Version 2.0.
https://www.apache.org/licenses/LICENSE-2.0
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.CategoryTheory.Functor.Derived.PointwiseRightDerived
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import MathlibExt.Algebra.Homology.KInjective.FunctorialResolution

/-!
# Computing right derived functors on K-injective complexes

A K-injective complex is a terminal computing object for a pointwise right
derived functor. Actual quasi-isomorphisms into K-injective complexes therefore
give pointwise existence, and the universal unit is invertible on those models.
The functorial resolution in a Grothendieck abelian category supplies the
replacement data without a boundedness or cohomological-dimension assumption.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD uH vH w

namespace CategoryTheory.Functor

private def terminalCostructuredArrowOfBijective
    {C : Type uC} [Category.{vC} C] {D : Type uD} [Category.{vD} D]
    (L : C ⥤ D) (Y : C)
    (hL : ∀ X : C, Function.Bijective (L.map : (X ⟶ Y) → (L.obj X ⟶ L.obj Y))) :
    IsTerminal (CostructuredArrow.mk (𝟙 (L.obj Y))) :=
  IsTerminal.ofUniqueHom
    (fun X => CostructuredArrow.homMk ((hL X.left).surjective X.hom).choose (by
      simp [((hL X.left).surjective X.hom).choose_spec]))
    (fun X f => by
      ext
      simp only [CostructuredArrow.homMk_left]
      apply (hL X.left).injective
      rw [((hL X.left).surjective X.hom).choose_spec]
      simpa using CostructuredArrow.w f)

private def terminalKInjectiveIndex
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D]
    (L : HomotopyCategory C (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsTerminal (CostructuredArrow.mk
      (𝟙 (L.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)))) := by
  have : L.IsLocalization (HomotopyCategory.subcategoryAcyclic C).trW := by
    rwa [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic]
  exact terminalCostructuredArrowOfBijective L _
    (fun X => CategoryTheory.ObjectProperty.rightOrthogonal.map_bijective_of_isTriangulated
      (CochainComplex.IsKInjective.rightOrthogonal I) L X)

private theorem pointwiseAtKInjective
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    F.HasPointwiseRightDerivedFunctorAt
      (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))
      ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I) := by
  rw [F.hasPointwiseRightDerivedFunctorAt_iff
    (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)).Q _]
  exact ⟨_, colimitOfDiagramTerminal (terminalKInjectiveIndex _ I) _⟩

/-- Actual quasi-isomorphisms into K-injective complexes give pointwise right
derived functors for every functor on the homotopy category. -/
theorem hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
    (hC : ∀ K : CochainComplex C ℤ, ∃ (I : CochainComplex C ℤ) (q : K ⟶ I),
      I.IsKInjective ∧ QuasiIso q) :
    F.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) := by
  intro X
  obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective X
  obtain ⟨I, q, hI, hq⟩ := hC K
  letI : I.IsKInjective := hI
  rw [F.hasPointwiseRightDerivedFunctorAt_iff_of_mem _
    ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map q)
    (by rwa [HomotopyCategory.quotient_map_mem_quasiIso_iff])]
  exact pointwiseAtKInjective F I

/-- The universal right-derived unit is invertible at a K-injective complex.
The conclusion follows from the terminal index computing the pointwise Kan extension. -/
theorem isIso_rightDerivedUnit_app_of_isKInjective
    {C : Type uC} [Category.{vC} C] [Abelian C]
    {D : Type uD} [Category.{vD} D] {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H)
    [F.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (L : HomotopyCategory C (ComplexShape.up ℤ) ⥤ D)
    [L.IsLocalization (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (RF : D ⥤ H) (α : F ⟶ L ⋙ RF)
    [RF.IsRightDerivedFunctor α (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))]
    (I : CochainComplex C ℤ) [I.IsKInjective] :
    IsIso (α.app ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I)) := by
  have hpt := Functor.isPointwiseLeftKanExtensionOfHasPointwiseRightDerivedFunctor
    (W := HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) (L := L) (F' := RF) (α := α)
  have hI := hpt (L.obj ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I))
  let X := (HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj I
  let t : CostructuredArrow L (L.obj X) := CostructuredArrow.mk (𝟙 (L.obj X))
  have hIso : IsIso (((LeftExtension.mk RF α).coconeAt (L.obj X)).ι.app t) :=
    hI.isIso_ι_app_of_isTerminal t (terminalKInjectiveIndex L I)
  have hcomponent : ((LeftExtension.mk RF α).coconeAt (L.obj X)).ι.app t =
      α.app X ≫ RF.map (𝟙 (L.obj X)) := by
    exact LeftExtension.coconeAt_ι_app (LeftExtension.mk RF α) (L.obj X) t
  have hunit : ((LeftExtension.mk RF α).coconeAt (L.obj X)).ι.app t = α.app X :=
    hcomponent.trans ((congrArg (fun f => α.app X ≫ f) (RF.map_id (L.obj X))).trans
      (Category.comp_id _))
  exact hunit ▸ hIso

/-- The existing functorial K-injective resolution supplies pointwise right
derivation on the entire homotopy category of a Grothendieck abelian category. -/
instance hasPointwiseRightDerivedFunctor_of_isGrothendieckAbelian
    {C : Type uC} [Category.{vC} C] [Abelian C] [IsGrothendieckAbelian.{w} C]
    {H : Type uH} [Category.{vH} H]
    (F : HomotopyCategory C (ComplexShape.up ℤ) ⥤ H) :
    F.HasPointwiseRightDerivedFunctor (HomotopyCategory.quasiIso C (ComplexShape.up ℤ)) :=
  F.hasPointwiseRightDerivedFunctor_of_exists_kInjective_resolutions
    (CochainComplex.exists_quasiIso_isKInjective_of_isGrothendieckAbelian (C := C))

end CategoryTheory.Functor
