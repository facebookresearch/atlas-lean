/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.SecondPageFunctor

/-!
# Bivariant input and coefficient maps for change-of-rings Tor

An R-module input map and an S-linear coefficient map act on the actual retained Tor
sequence. Their E₂ maps commute by native naturality of the outer left-derived coefficient
transformation on the genuine inner S-module Tor map. Native successor-homology transitions
extend the square to every page retained from E₂. These are actual spectral maps rather
than compatibility equations supplied as inputs.

The result constructs the change-of-rings sequence as a functor in both variables from
E₂ onward. The same square on actual total homology follows through the already earned
ordinary R-Tor comparison and ordinary derived coefficient naturality.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The actual coefficient map restricted to the native pages beginning at E₂. -/
def coefficientFromTwoMap (f : R →+* S) {N N' : ModuleCat.{u} S}
    (h : N ⟶ N') (M : ModuleCat.{u} R) :
    torSequenceFromTwo f N M ⟶ torSequenceFromTwo f N' M :=
  SpectralSequence.fromPageMap (coefficientSequenceMap f h M) 2 (by decide)

/-- Actual coefficient maps form a functor on the retained spectral sequence. -/
def coefficientSequenceFunctor (f : R →+* S) (M : ModuleCat.{u} R) :
    ModuleCat.{u} S ⥤
      SpectralSequence (ModuleCat.{u} R) (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 2 where
  obj N := torSequenceFromTwo f N M
  map h := coefficientFromTwoMap f h M
  map_id N := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono (secondPageDerivedIso f N M p q).hom).1
    change ((coefficientSequenceMap f (𝟙 N) M).hom 2).f (p, q) ≫ _ = 𝟙 _ ≫ _
    rw [secondPageDerivedIso_coefficient_naturality, coefficientTransformation_id,
      NatTrans.leftDerived_id]
    simp only [NatTrans.id_app, Category.comp_id, Category.id_comp]
  map_comp h k := by
    apply SpectralSequence.hom_ext_of_start
    apply HomologicalComplex.hom_ext
    rintro ⟨p, q⟩
    apply (cancel_mono (secondPageDerivedIso f _ M p q).hom).1
    change ((coefficientSequenceMap f (h ≫ k) M).hom 2).f (p, q) ≫ _ =
      (((coefficientSequenceMap f h M).hom 2).f (p, q) ≫
        ((coefficientSequenceMap f k M).hom 2).f (p, q)) ≫ _
    rw [secondPageDerivedIso_coefficient_naturality, Category.assoc,
      secondPageDerivedIso_coefficient_naturality, ← Category.assoc,
      secondPageDerivedIso_coefficient_naturality, Category.assoc,
      coefficientTransformation_comp, NatTrans.leftDerived_comp]
    rfl

/-- Module-input and coefficient maps commute on every retained page of the actual sequence. -/
theorem moduleInputSequenceMap_coefficient_naturality (f : R →+* S)
    {M M' : ModuleCat.{u} R} (g : M ⟶ M') {N N' : ModuleCat.{u} S} (h : N ⟶ N') :
    moduleInputSequenceMap f N g ≫ coefficientFromTwoMap f h M' =
      coefficientFromTwoMap f h M ≫ moduleInputSequenceMap f N' g := by
  apply SpectralSequence.hom_ext_of_start
  apply HomologicalComplex.hom_ext
  rintro ⟨p, q⟩
  apply (cancel_mono (secondPageDerivedIso f N' M' p q).hom).1
  change (((moduleSequenceMap (ModuleComparison.choose f g) N).hom 2).f (p, q) ≫
      ((coefficientSequenceMap f h M').hom 2).f (p, q)) ≫ _ =
    (((coefficientSequenceMap f h M).hom 2).f (p, q) ≫
      ((moduleSequenceMap (ModuleComparison.choose f g) N').hom 2).f (p, q)) ≫ _
  rw [Category.assoc, secondPageDerivedIso_coefficient_naturality, ← Category.assoc,
    secondPageDerivedIso_module_naturality, Category.assoc,
    secondPageDerivedIso_module_naturality, ← Category.assoc,
    secondPageDerivedIso_coefficient_naturality, Category.assoc]
  exact congrArg (fun a => (secondPageDerivedIso f N M p q).hom ≫ a)
    ((NatTrans.leftDerived (coefficientTransformation f h) p).
      naturality ((innerScalarTor f q).map g))

/-- The actual retained spectral sequence is a functor in both module inputs and S coefficients. -/
def bivariantSequenceFunctor (f : R →+* S) :
    ModuleCat.{u} R ⥤ (ModuleCat.{u} S ⥤
      SpectralSequence (ModuleCat.{u} R) (fun r => ComplexShape.spectralSequenceNat (-r, r - 1)) 2) where
  obj M := coefficientSequenceFunctor f M
  map g := {
    app N := moduleInputSequenceMap f N g
    naturality {N N'} h := (moduleInputSequenceMap_coefficient_naturality f g h).symm }
  map_id M := by
    apply NatTrans.ext
    funext N
    exact (moduleSequenceFunctor f N).map_id M
  map_comp g h := by
    apply NatTrans.ext
    funext N
    exact (moduleSequenceFunctor f N).map_comp g h

/-- Ordinary R-Tor input maps commute with the actual restricted S-coefficient maps. -/
theorem moduleTorMap_coefficient_naturality (f : R →+* S)
    {M M' : ModuleCat.{u} R} (g : M ⟶ M') {N N' : ModuleCat.{u} S}
    (h : N ⟶ N') (n : ℕ) :
    moduleTorMap f N g n ≫ abutmentCoefficientMap f h M' n =
      abutmentCoefficientMap f h M n ≫ moduleTorMap f N' g n :=
  (NatTrans.leftDerived
    ((curriedTensor (ModuleCat.{u} R)).map ((ModuleCat.restrictScalars f).map h)) n).naturality g

/-- The actual total-homology input map commutes with the actual total coefficient map.
The square is earned from the ordinary R-Tor square and the original total comparison. -/
theorem moduleTotalHomologyMap_coefficient_naturality (f : R →+* S)
    {M M' : ModuleCat.{u} R} (g : M ⟶ M') {N N' : ModuleCat.{u} S}
    (h : N ⟶ N') (n : ℕ) :
    HomologicalComplex.homologyMap (moduleTotalMap (ModuleComparison.choose f g) N) n ≫
        HomologicalComplex.homologyMap (total.map (coefficientBicomplexMap f h M') (.down ℕ)) n =
      HomologicalComplex.homologyMap (total.map (coefficientBicomplexMap f h M) (.down ℕ)) n ≫
        HomologicalComplex.homologyMap (moduleTotalMap (ModuleComparison.choose f g) N') n := by
  apply (cancel_mono (totalHomologyTorIso f N' M' n).hom).1
  rw [Category.assoc, totalHomologyTorIso_coefficient_naturality, ← Category.assoc,
    totalHomologyTorIso_module_naturality, Category.assoc,
    totalHomologyTorIso_module_naturality, ← Category.assoc,
    totalHomologyTorIso_coefficient_naturality, Category.assoc,
    moduleTorMap_coefficient_naturality]

end ModuleCat.DerivedTensor.ChangeOfRingsTor
