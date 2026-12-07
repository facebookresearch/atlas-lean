/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Authors: Tsutomu Okano (with Codex assistance). -/

module

public import MathlibExt.Algebra.Homology.InverseSystemKInjectiveReplacement
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Actual unbounded derived inverse limit and native holim on system models

Native holim of a complex of inverse systems inverts quasi-isomorphisms under
exact countable products and descends through the full native derived
localization. Its unit is the original actual strict-limit comparison.

The actual inclusion of termwise injective K-injective system complexes is
used as a native localizer morphism. When this inclusion is a native right
derivability structure, the native total right-derived strict-limit functor
exists. Native K-injectivity makes its model maps homotopy equivalences, and
the original comparison is invertible on these actual models. Native
derivability and uniqueness therefore earn the actual Rlim/holim comparison.
This unbounded model-derivability condition is an explicit mathematical input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex Opposite

namespace CochainComplex.InverseSystemUnboundedDerivedHolim

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
  [HasCountableProducts C] [CountableAB4Star C] [HasLimitsOfShape ℕᵒᵖ C]
  [EnoughInjectives C] [HasCountableProducts (CochainComplex C ℤ)]
  [HasLimitsOfShape ℕᵒᵖ (CochainComplex C ℤ)]
  [HasDerivedCategory C] [HasDerivedCategory (ℕᵒᵖ ⥤ C)]

local instance : EnoughInjectives (ℕᵒᵖ ⥤ C) := CategoryTheory.InverseTower.enoughInjectives_inverseTower

abbrev W := HomologicalComplex.quasiIso (ℕᵒᵖ ⥤ C) (ComplexShape.up ℤ)

/-- Actual unbounded termwise injective K-injective system complexes. -/
def modelProperty : ObjectProperty (CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :=
  fun I => I.IsKInjective ∧ ∀ i : ℤ, Injective (I.X i)

abbrev Models := (modelProperty (C := C)).FullSubcategory
abbrev modelInclusion : Models (C := C) ⥤ CochainComplex (ℕᵒᵖ ⥤ C) ℤ := (modelProperty (C := C)).ι

instance model_isKInjective (I : Models (C := C)) : I.obj.IsKInjective := I.property.1
instance model_injective (I : Models (C := C)) (i : ℤ) : Injective (I.obj.X i) := I.property.2 i

/-- The actual model inclusion, with the inverse image of actual quasi-isomorphisms. -/
def modelLocalizer : LocalizerMorphism ((W (C := C)).inverseImage (modelInclusion (C := C))) (W (C := C)) where
  functor := modelInclusion (C := C)
  map := by rfl

abbrev strictQ := (lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The full unbounded native holim functor is the original tower functor followed by native holim. -/
def holimFunctor : CochainComplex (ℕᵒᵖ ⥤ C) ℤ ⥤ CochainComplex C ℤ :=
  HomologicalComplex.complexOfFunctorsToFunctorToComplex ⋙ sequentialHomotopyLimitFunctor

abbrev holimQ := holimFunctor (C := C) ⋙ DerivedCategory.Q

theorem holimQ_inverts : (W (C := C)).IsInvertedBy (holimQ (C := C)) := by
  intro I J a ha
  haveI : QuasiIso a := ha
  haveI := InverseSystemHolimPlus.systemHolimMap_quasiIso a
  exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    ((holimFunctor (C := C)).map a) (by assumption)

def derivedHolim : DerivedCategory (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory C :=
  Localization.lift (holimQ (C := C)) (holimQ_inverts (C := C)) DerivedCategory.Q

def holimFactor : DerivedCategory.Q ⋙ derivedHolim (C := C) ≅ holimQ (C := C) :=
  Localization.Lifting.iso DerivedCategory.Q (W (C := C)) (holimQ (C := C)) (derivedHolim (C := C))

/-- The original actual strict-limit comparison in the full native derived category. -/
def comparisonQ : strictQ (C := C) ⟶ holimQ (C := C) where
  app I := DerivedCategory.Q.map (InverseSystemInjectiveModels.comparison I)
  naturality {I J} a := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact Functor.congr_map _ (InverseSystemInjectiveModels.comparison_naturality a)

def holimUnit : strictQ (C := C) ⟶ DerivedCategory.Q ⋙ derivedHolim (C := C) :=
  comparisonQ (C := C) ≫ (holimFactor (C := C)).inv

/-- The actual full native holim unit computes precisely when the original
strict comparison is a quasi-isomorphism. -/
theorem holimUnit_isIso_iff_comparison (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    IsIso ((holimUnit (C := C)).app I) ↔ QuasiIso (InverseSystemInjectiveModels.comparison I) := by
  constructor
  · intro h
    haveI := h
    have he : (comparisonQ (C := C)).app I =
        (holimUnit (C := C)).app I ≫ (holimFactor (C := C)).hom.app I := by
      simp only [holimUnit, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]
    haveI : IsIso ((comparisonQ (C := C)).app I) := by rw [he]; infer_instance
    exact (DerivedCategory.isIso_Q_map_iff_quasiIso (InverseSystemInjectiveModels.comparison I)).mp inferInstance
  · intro h
    haveI := h
    dsimp only [holimUnit, comparisonQ, NatTrans.comp_app]
    infer_instance

/-- On actual model objects, quasi-isomorphisms are native homotopy equivalences,
so strict limit inverts the original model weak equivalences. -/
theorem strictDerives : (modelLocalizer (C := C)).Derives (strictQ (C := C)) := by
  intro I J a ha
  haveI : QuasiIso a.hom := ha
  have he := (CochainComplex.IsKInjective.quasiIso_iff a.hom).mp ha
  haveI : QuasiIso (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom) :=
    homotopyEquivalences_le_quasiIso C (ComplexShape.up ℤ) _
      ((lim (J := ℕᵒᵖ) (C := C)).homotopyEquivalences_mapHomologicalComplex_map a.hom he)
  exact Localization.inverts DerivedCategory.Q (HomologicalComplex.quasiIso C (ComplexShape.up ℤ))
    (((lim (J := ℕᵒᵖ) (C := C)).mapHomologicalComplex (ComplexShape.up ℤ)).map a.hom) (by assumption)

section Derivation

variable [(modelLocalizer (C := C)).IsRightDerivabilityStructure]

instance strictQ_hasPointwiseRightDerived : (strictQ (C := C)).HasPointwiseRightDerivedFunctor (W (C := C)) :=
  (strictDerives (C := C)).hasPointwiseRightDerivedFunctor

/-- The actual full native total right-derived inverse-limit functor. -/
def derivedLimit : DerivedCategory (ℕᵒᵖ ⥤ C) ⥤ DerivedCategory C :=
  (strictQ (C := C)).totalRightDerived DerivedCategory.Q (W (C := C))

abbrev unit : strictQ (C := C) ⟶ DerivedCategory.Q ⋙ derivedLimit (C := C) :=
  (strictQ (C := C)).totalRightDerivedUnit DerivedCategory.Q (W (C := C))

instance derivedLimit_isRightDerived : (derivedLimit (C := C)).IsRightDerivedFunctor
    (unit (C := C)) (W (C := C)) := by
  dsimp only [derivedLimit, unit]
  infer_instance

/-- Actual termwise injective model degrees earn the original comparison and
therefore its full native holim-unit isomorphism. -/
instance holimUnit_model_isIso (I : Models (C := C)) : IsIso ((holimUnit (C := C)).app I.obj) :=
  (holimUnit_isIso_iff_comparison I.obj).mpr
    (InverseSystemInjectiveModels.comparison_quasiIso_of_injective I.obj)

instance derivedHolim_isRightDerived : (derivedHolim (C := C)).IsRightDerivedFunctor
    (holimUnit (C := C)) (W (C := C)) :=
  (strictDerives (C := C)).isRightDerivedFunctor_of_isIso (holimUnit (C := C)) (fun I => inferInstance)

/-- The comparison is the actual universal right-derived map. -/
def comparison : derivedLimit (C := C) ⟶ derivedHolim (C := C) :=
  (derivedLimit (C := C)).rightDerivedDesc (unit (C := C)) (W (C := C))
    (derivedHolim (C := C)) (holimUnit (C := C))

instance comparison_isIso : IsIso (comparison (C := C)) :=
  ((derivedLimit (C := C)).isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    (unit (C := C)) (W (C := C)) (derivedHolim (C := C)) (holimUnit (C := C))).mp inferInstance

@[reassoc]
theorem unit_comparison_factor (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) :
    (unit (C := C)).app I ≫ (comparison (C := C)).app (DerivedCategory.Q.obj I) ≫
        (holimFactor (C := C)).hom.app I = DerivedCategory.Q.map (InverseSystemInjectiveModels.comparison I) := by
  rw [comparison, ← Category.assoc, Functor.rightDerived_fac_app]
  simp only [holimUnit, NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id] <;> rfl

/-- The native right resolution has actual unbounded model objects and an actual unit map. -/
def replacement (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : (modelLocalizer (C := C)).RightResolution I :=
  Classical.arbitrary _

def actualReplacement (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) : InverseSystemKInjectiveReplacement.Replacement I where
  X := (replacement I).X₁.obj
  w := (replacement I).w
  injective i := inferInstance
  isKInjective := inferInstance
  quasiIso := (replacement I).hw

/-- The actual full native right-derived unit computes an unbounded K-injective
system complex through that actual native replacement. -/
theorem unit_isIso_of_isKInjective (I : CochainComplex (ℕᵒᵖ ⥤ C) ℤ) [I.IsKInjective] :
    IsIso ((unit (C := C)).app I) := by
  haveI : IsIso ((holimUnit (C := C)).app I) :=
    (holimUnit_isIso_iff_comparison I).mpr
      (InverseSystemKInjectiveReplacement.comparison_quasiIso I (actualReplacement I))
  have he : (unit (C := C)).app I = (holimUnit (C := C)).app I ≫
      inv ((comparison (C := C)).app (DerivedCategory.Q.obj I)) := by
    apply (cancel_mono ((comparison (C := C)).app (DerivedCategory.Q.obj I))).1
    rw [comparison, Functor.rightDerived_fac_app]
    simp only [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  rw [he]
  infer_instance

end Derivation

end CochainComplex.InverseSystemUnboundedDerivedHolim
