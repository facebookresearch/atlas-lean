/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CoefficientFamilies
public import MathlibExt.Algebra.Homology.CartanEilenberg.RowHomologyNaturality
public import MathlibExt.Algebra.Homology.CartanEilenberg.MappedAugmentationNaturality
public import MathlibExt.Algebra.Homology.SpectralSequence.StartingPage

/-!
# Actual module-input comparisons of the change-of-rings Tor model

An R-linear map M→M' lifts to the actual native projective resolutions. Scalar extension
maps that chain lift, and the existing projective horseshoe comparison theorem supplies a
strict comparison between the two actual normalized CE models. Tensor with N and exact
restriction give the same coefficient bicomplex, total and spectral maps as before.

A comparison stores its actual chain lift, augmentation law and strict CE comparison.
It stores no page, abutment or desired compatibility certificate. The native lifting and
CE existence theorems construct such data for every module map. Later-page functoriality
will follow from the earned E₂ calculation, without claiming that the noncanonical strict
CE lifts themselves form a functor.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Scalar extension maps the actual chosen-projective-resolution chain lift. -/
def extendedResolutionMap (f : R →+* S) {M M' : ModuleCat.{u} R}
    (ν : (projectiveResolution M).complex ⟶ (projectiveResolution M').complex) :
    extendedResolution f M ⟶ extendedResolution f M' := by
  letI := scalarExtension_additive f
  exact ((scalarExtension f).mapHomologicalComplex (.down ℕ)).map ν

/-- Actual projective and CE comparison data over a module input map.
No E₂ or ordinary Tor compatibility equation is included as input data. -/
structure ModuleComparison (f : R →+* S) {M M' : ModuleCat.{u} R} (g : M ⟶ M') where
  /-- An actual chain map between the native chosen projective resolutions. -/
  resolutionHom : (projectiveResolution M).complex ⟶ (projectiveResolution M').complex
  /-- The chain map retains the original module map under the augmentations. -/
  comm_π_zero : resolutionHom.f 0 ≫ (projectiveResolution M').π.f 0 =
    (projectiveResolution M).π.f 0 ≫ g
  /-- An actual strict CE comparison over the extended input chain map. -/
  ceHom : HomologicalComplex.CartanEilenbergResolution.Hom
    (cartanEilenbergModel f M) (cartanEilenbergModel f M')
    (extendedResolutionMap f resolutionHom)

/-- Native projective lifts and actual horseshoe comparisons supply data for every module map. -/
def ModuleComparison.choose (f : R →+* S) {M M' : ModuleCat.{u} R} (g : M ⟶ M') :
    ModuleComparison f g := by
  let ν := ProjectiveResolution.lift g (projectiveResolution M) (projectiveResolution M')
  exact ⟨ν, ProjectiveResolution.lift_commutes_zero g _ _,
    (HomologicalComplex.CartanEilenbergResolution.nonempty_hom
      (cartanEilenbergModel f M) (cartanEilenbergModel f M')
      (extendedResolutionMap f ν)).some⟩

variable {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}

/-- The actual coefficient bicomplex map of an input comparison, for arbitrary N. -/
def moduleBicomplexMap (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    coefficientBicomplex f N M ⟶ coefficientBicomplex f N M' :=
  (((coefficientTensor f N).mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).map
    d.ceHom.bicomplexHom

/-- The actual native spectral map induced by the same module input comparison. -/
def moduleSequenceMap (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    spectralSequence f N M ⟶ spectralSequence f N M' :=
  partialTotalSpectralSequenceMap (moduleBicomplexMap d N)

/-- The native input map restricted to the actual pages beginning at E₂. -/
def moduleSequenceFromTwoMap (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    SpectralSequence.fromPage (spectralSequence f N M) 2 (by decide) ⟶
      SpectralSequence.fromPage (spectralSequence f N M') 2 (by decide) :=
  SpectralSequence.fromPageMap (moduleSequenceMap d N) 2 (by decide)

/-- The actual native total map of the same coefficient bicomplex comparison. -/
def moduleTotalMap (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    (coefficientBicomplex f N M).total (.down ℕ) ⟶
      (coefficientBicomplex f N M').total (.down ℕ) :=
  total.map (moduleBicomplexMap d N) (.down ℕ)

/-- The actual endpoint map of the same module comparison, in total degree n. -/
def moduleEndpointMap (d : ModuleComparison f g) (N : ModuleCat.{u} S) (n : ℕ) :
    (coefficientBicomplex f N M).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ)) ⟶
      (coefficientBicomplex f N M').partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ)) :=
  partialTotalEndpointMap (moduleBicomplexMap d N) n

/-- The ordinary R-Tor module-input map is the actual native left-derived functor map. -/
def moduleTorMap (f : R →+* S) (N : ModuleCat.{u} S) {M M' : ModuleCat.{u} R}
    (g : M ⟶ M') (n : ℕ) : abutment f N M n ⟶ abutment f N M' n :=
  (((curriedTensor (ModuleCat.{u} R)).obj ((ModuleCat.restrictScalars f).obj N)).leftDerived n).map g

end ModuleCat.DerivedTensor.ChangeOfRingsTor
