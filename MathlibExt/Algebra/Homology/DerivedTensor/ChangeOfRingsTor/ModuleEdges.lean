/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ModuleTotalNaturality
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.EdgeNaturality

/-!
# Module-input naturality of the change-of-rings Tor five-term maps

The actual CE module comparison gives one bicomplex map. The native partial-total
transgression and edge squares for that map, together with the earned E₂ and ordinary
R-Tor input-map calculations, give the four displayed module-input squares. The source
and target degrees and the actual page-two differential are the original ones.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]
  {f : R →+* S} {M M' : ModuleCat.{u} R} {g : M ⟶ M'}

/-- The actual d₂ transgression preserves the genuine inner S-module Tor input map. -/
theorem transgression_module_naturality (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    (outerCoefficientTor f N 2).map ((innerScalarTor f 0).map g) ≫ transgression f N M' =
      transgression f N M ≫ (outerCoefficientTor f N 0).map ((innerScalarTor f 1).map g) := by
  have s₁ : CommSq (secondPageDerivedIso f N M 2 0).inv
      ((outerCoefficientTor f N 2).map ((innerScalarTor f 0).map g))
      (((moduleSequenceMap d N).hom 2).f (2, 0)) (secondPageDerivedIso f N M' 2 0).inv :=
    ⟨(secondPageDerivedIso_inv_module_naturality d N 2 0).symm⟩
  have s₂ : CommSq (((spectralSequence f N M).page 2).d (2, 0) (0, 1))
      (((moduleSequenceMap d N).hom 2).f (2, 0)) (((moduleSequenceMap d N).hom 2).f (0, 1))
      (((spectralSequence f N M').page 2).d (2, 0) (0, 1)) :=
    ⟨(((moduleSequenceMap d N).hom 2).comm (2, 0) (0, 1)).symm⟩
  have s₃ : CommSq (secondPageDerivedIso f N M 0 1).hom
      (((moduleSequenceMap d N).hom 2).f (0, 1))
      ((outerCoefficientTor f N 0).map ((innerScalarTor f 1).map g))
      (secondPageDerivedIso f N M' 0 1).hom :=
    ⟨(secondPageDerivedIso_module_naturality d N 0 1).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The actual degree-two edge preserves the ordinary R-Tor and outer inner-Tor input maps. -/
theorem edgeTwo_module_naturality (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    moduleTorMap f N g 2 ≫ edgeTwo f N M' =
      edgeTwo f N M ≫ (outerCoefficientTor f N 2).map ((innerScalarTor f 0).map g) := by
  let φ := moduleBicomplexMap d N
  have s₁ : CommSq (endpointTorIso f N M 2).inv (moduleTorMap f N g 2)
      (moduleEndpointMap d N 2) (endpointTorIso f N M' 2).inv :=
    ⟨(endpointTorIso_inv_module_naturality d N 2).symm⟩
  have s₂ : CommSq (coefficientBicomplex f N M).partialTotalFiveTermFirst
      (moduleEndpointMap d N 2) (((moduleSequenceMap d N).hom 2).f (2, 0))
      (coefficientBicomplex f N M').partialTotalFiveTermFirst :=
    ⟨(partialTotalFiveTermFirst_naturality φ).symm⟩
  have s₃ : CommSq (secondPageDerivedIso f N M 2 0).hom
      (((moduleSequenceMap d N).hom 2).f (2, 0))
      ((outerCoefficientTor f N 2).map ((innerScalarTor f 0).map g))
      (secondPageDerivedIso f N M' 2 0).hom :=
    ⟨(secondPageDerivedIso_module_naturality d N 2 0).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The actual vertical-axis edge into ordinary Tor₁ is natural in M. -/
theorem edgeOneIn_module_naturality (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    (outerCoefficientTor f N 0).map ((innerScalarTor f 1).map g) ≫ edgeOneIn f N M' =
      edgeOneIn f N M ≫ moduleTorMap f N g 1 := by
  let φ := moduleBicomplexMap d N
  have s₁ : CommSq (secondPageDerivedIso f N M 0 1).inv
      ((outerCoefficientTor f N 0).map ((innerScalarTor f 1).map g))
      (((moduleSequenceMap d N).hom 2).f (0, 1)) (secondPageDerivedIso f N M' 0 1).inv :=
    ⟨(secondPageDerivedIso_inv_module_naturality d N 0 1).symm⟩
  have s₂ : CommSq (coefficientBicomplex f N M).partialTotalFiveTermThird
      (((moduleSequenceMap d N).hom 2).f (0, 1)) (moduleEndpointMap d N 1)
      (coefficientBicomplex f N M').partialTotalFiveTermThird :=
    ⟨(partialTotalFiveTermThird_naturality φ).symm⟩
  have s₃ : CommSq (endpointTorIso f N M 1).hom (moduleEndpointMap d N 1)
      (moduleTorMap f N g 1) (endpointTorIso f N M' 1).hom :=
    ⟨(endpointTorIso_module_naturality d N 1).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The actual horizontal-axis edge out of ordinary Tor₁ is natural in M. -/
theorem edgeOneOut_module_naturality (d : ModuleComparison f g) (N : ModuleCat.{u} S) :
    moduleTorMap f N g 1 ≫ edgeOneOut f N M' =
      edgeOneOut f N M ≫ (outerCoefficientTor f N 1).map ((innerScalarTor f 0).map g) := by
  let φ := moduleBicomplexMap d N
  have s₁ : CommSq (endpointTorIso f N M 1).inv (moduleTorMap f N g 1)
      (moduleEndpointMap d N 1) (endpointTorIso f N M' 1).inv :=
    ⟨(endpointTorIso_inv_module_naturality d N 1).symm⟩
  have s₂ : CommSq (coefficientBicomplex f N M).partialTotalFiveTermLast
      (moduleEndpointMap d N 1) (((moduleSequenceMap d N).hom 2).f (1, 0))
      (coefficientBicomplex f N M').partialTotalFiveTermLast :=
    ⟨(partialTotalFiveTermLast_naturality φ).symm⟩
  have s₃ : CommSq (secondPageDerivedIso f N M 1 0).hom
      (((moduleSequenceMap d N).hom 2).f (1, 0))
      ((outerCoefficientTor f N 1).map ((innerScalarTor f 0).map g))
      (secondPageDerivedIso f N M' 1 0).hom :=
    ⟨(secondPageDerivedIso_module_naturality d N 1 0).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

end ModuleCat.DerivedTensor.ChangeOfRingsTor
