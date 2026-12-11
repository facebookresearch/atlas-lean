/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Homology.DerivedCategory.InjectiveResolutionCanonicalSingleReader

/-!
# Degree-zero units through an injective resolution

Let I be an injective resolution of X and let F be additive. The augmentation
X → I⁰ gives a map F(X) → Z⁰(F(I)). Passing to homology and then through
extension by zero gives F(X) → H⁰(F(I)). Composing with the bounded-derived
model isomorphism recovers the unit on the single object; composing further
with the singleton comparison gives F(X) → R⁰F(X).
These identities retain the augmentation in the resolution comparison.
-/

@[expose] public noncomputable section

universe uC vC wC uD vD wD

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace CategoryTheory.InjectiveResolution

variable {C : Type uC} [Category.{vC} C] [Abelian C] [EnoughInjectives C]
  [HasDerivedCategory.{wC} C]
  {D : Type uD} [Category.{vD} D] [Abelian D] [HasDerivedCategory.{wD} D]
  {X : C} (I : InjectiveResolution X) (F : C ⥤ D) [F.Additive]

/-- The augmentation gives F(X) → H⁰(F(I)) through cycles, homology, and the inverse extension
isomorphism. -/
def actualSingleUnitReadout :
    F.obj X ⟶ ((F.mapHomologicalComplex (.up ℤ)).obj I.cochainComplex).homology 0 :=
  I.toRightDerivedZero' F ≫
    (CochainComplex.isoHomologyπ₀ ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)).hom ≫
    (I.coefficientExtendHomologyIso F 0).inv

/-- Composing the degree-zero map to cycles with the cycle inclusion gives F(X → I⁰). -/
@[reassoc]
theorem actualSingleUnitReadout_cycles_factor :
    I.toRightDerivedZero' F ≫ ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex).iCycles 0 =
      F.map (I.ι.f 0) :=
  I.toRightDerivedZero'_comp_iCycles F

/-- The augmentation readout followed by the resolution comparison equals F(X) → R⁰F(X). -/
@[reassoc]
theorem actualSingleUnitReadout_nativeReader :
    I.actualSingleUnitReadout F ≫ I.nativePlusSingleReader F 0 = F.toRightDerivedZero.app X := by
  rw [nativePlusSingleReader_eq_extendedOrdinary]
  simp only [actualSingleUnitReadout, extendedOrdinaryReader, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp]
  exact (I.toRightDerivedZero_eq F).symm

/-- The augmentation readout followed by the bounded-derived model isomorphism equals the singleton
unit. -/
@[reassoc]
theorem actualSingleUnitReadout_modelUnit :
    I.actualSingleUnitReadout F ≫ (I.plusSingleModelCohomologyIso F 0).hom =
      (F.rightDerivedFunctorPlusSingleUnit 0).app X := by
  apply (cancel_mono (F.rightDerivedFunctorPlusSingleIso 0).hom.app X).1
  rw [Category.assoc]
  change I.actualSingleUnitReadout F ≫ I.nativePlusSingleReader F 0 = _
  rw [actualSingleUnitReadout_nativeReader]
  have h := congrArg (fun α => α.app X) F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero
  simpa only [NatTrans.comp_app] using h.symm

/-- The singleton unit, singleton comparison, and resolution isomorphism recover the augmentation
map to homology. -/
@[reassoc]
theorem actualSingleUnitReadout_modelUnit_nativeResolution :
    I.actualSingleUnitReadout F ≫ (I.plusSingleModelCohomologyIso F 0).hom ≫
        (F.rightDerivedFunctorPlusSingleIso 0).hom.app X ≫ (I.isoRightDerivedObj F 0).hom =
      I.toRightDerivedZero' F ≫
        (CochainComplex.isoHomologyπ₀ ((F.mapHomologicalComplex (.up ℕ)).obj I.cocomplex)).hom := by
  rw [actualSingleUnitReadout_modelUnit]
  exact F.rightDerivedFunctorPlusSingleUnit_comp_singleIso_zero_resolution X I

/-- Composing the singleton comparison with the resolution isomorphism gives the extension homology
map in every degree. -/
@[reassoc]
theorem nativePlusSingleReader_resolution_readout (p : ℕ) :
    I.nativePlusSingleReader F p ≫ (I.isoRightDerivedObj F p).hom =
      (I.coefficientExtendHomologyIso F p).hom := by
  rw [nativePlusSingleReader_eq_extendedOrdinary]
  simp only [extendedOrdinaryReader, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end CategoryTheory.InjectiveResolution
