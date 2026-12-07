/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CartanEilenbergModel
public import MathlibExt.Algebra.Homology.PartialTotalEndpointVanishing
public import MathlibExt.Algebra.Homology.PartialTotalLowDegreeFiltration
public import MathlibExt.Algebra.Homology.PartialTotalFiveTerm
public import MathlibExt.Algebra.Homology.PartialTotalFiveTermNaturality

/-!
# Actual finite convergence and edge maps for change-of-rings Tor

The CE coefficient bicomplex is first quadrant. Existing partial-total endpoint stabilization
identifies each sufficiently late page coordinate with its actual image quotient in total
homology. The existing endpoint-homology map and earned coefficient total augmentation
identify that homology with ordinary Tor over R. The filtration is finite in each total
degree: negative stages vanish, and stages containing that total degree are exhaustive.

The degree-two transgression and the degree-one/degree-two edge maps are the actual maps
of that same partial-total spectral sequence, transported through earned E₂/abutment
identifications. No E∞, convergence or edge comparison is supplied as a certificate.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The ordinary R-valued Tor abutment, with actual restricted S-coefficient N. -/
abbrev abutment (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) :
    ModuleCat.{u} R :=
  (((curriedTensor (ModuleCat.{u} R)).obj
    ((ModuleCat.restrictScalars f).obj N)).leftDerived n).obj M

/-- The actual spectral endpoint abutment computes ordinary Tor through total homology. -/
def endpointTorIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n : ℕ) :
    (coefficientBicomplex f N M).partialTotalSpectralObject.stableIntervalAbutment (-(n : ℤ)) ≅
      abutment f N M n :=
  (coefficientBicomplex f N M).partialTotalSpectralAbutmentHomologyIso n ≪≫
    totalHomologyTorIso f N M n

/-- A sufficiently late page coordinate is its actual successive image quotient in the
Tor endpoint filtration. Only the coordinate bounds p<r and q+2≤r are required. -/
def stableTorPageImageIso (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R)
    (r : ℤ) (hr : 1 ≤ r) (p q : ℕ) (hp : (p : ℤ) < r) (hq : (q : ℤ) + 2 ≤ r) :
    ((spectralSequence f N M).page r hr).X (p, q) ≅
      cokernel ((coefficientBicomplex f N M).partialTotalSpectralObject.stableIntervalImageMap
        (-(p : ℤ) - (q : ℤ))
        (CategoryTheory.Abelian.SpectralObject.coreE₁IncreasingHomologicalNat.le₁₂ (p, q))) :=
  (coefficientBicomplex f N M).partialTotalStablePageImageCokernelIso r hr p q hp hq

/-- The finite endpoint filtration is exhaustive once its stage contains the total degree.
The endpoint is ordinary Tor via endpointTorIso, so this is actual abutment convergence. -/
theorem torEndpointFiltration_exhaustive (f : R →+* S)
    (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) (n i : ℕ) (hni : n ≤ i) :
    IsIso (image.ι ((coefficientBicomplex f N M).partialTotalSpectralObject.
      stableIntervalStepToAbutment (-(n : ℤ)) ((i : ℤ) : EInt))) :=
  (coefficientBicomplex f N M).partialTotalStageImageInclusion_isIso n i hni

/-- The actual E₂ transgression in ordinary outer-Tor notation, with its bidegree (2,0)→(0,1). -/
def transgression (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    (outerCoefficientTor f N 2).obj ((innerScalarTor f 0).obj M) ⟶
      (outerCoefficientTor f N 0).obj ((innerScalarTor f 1).obj M) :=
  (secondPageDerivedIso f N M 2 0).inv ≫
    ((spectralSequence f N M).page 2).d (2, 0) (0, 1) ≫
      (secondPageDerivedIso f N M 0 1).hom

/-- The actual degree-two edge from ordinary Tor into the E₂ horizontal-axis object. -/
def edgeTwo (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    abutment f N M 2 ⟶ (outerCoefficientTor f N 2).obj ((innerScalarTor f 0).obj M) :=
  (endpointTorIso f N M 2).inv ≫ (coefficientBicomplex f N M).partialTotalFiveTermFirst ≫
    (secondPageDerivedIso f N M 2 0).hom

/-- The actual vertical-axis edge into first ordinary Tor. -/
def edgeOneIn (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    (outerCoefficientTor f N 0).obj ((innerScalarTor f 1).obj M) ⟶ abutment f N M 1 :=
  (secondPageDerivedIso f N M 0 1).inv ≫ (coefficientBicomplex f N M).partialTotalFiveTermThird ≫
    (endpointTorIso f N M 1).hom

/-- The actual horizontal-axis edge from first ordinary Tor. -/
def edgeOneOut (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    abutment f N M 1 ⟶ (outerCoefficientTor f N 1).obj ((innerScalarTor f 0).obj M) :=
  (endpointTorIso f N M 1).inv ≫ (coefficientBicomplex f N M).partialTotalFiveTermLast ≫
    (secondPageDerivedIso f N M 1 0).hom

/-- The actual degree-one horizontal edge is epic, by the existing first-quadrant
five-term image-quotient computation and the earned coordinate isomorphisms. -/
theorem edgeOneOut_epi (f : R →+* S) (N : ModuleCat.{u} S) (M : ModuleCat.{u} R) :
    Epi (edgeOneOut f N M) := by
  dsimp only [edgeOneOut]
  infer_instance

end ModuleCat.DerivedTensor.ChangeOfRingsTor
