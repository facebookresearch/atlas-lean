/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CoefficientNaturality

/-!
# Ordinary Tor coefficient naturality of the transgression and edges

These are the actual first-quadrant maps transported through the earned ordinary Tor
charts. The same S-linear coefficient map induces the page, endpoint and ordinary Tor
maps. The inverse-chart squares follow from the forward squares, and their composites
with the native edge squares give naturality of the displayed change-of-rings maps.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- The inverse E₂ chart preserves the same actual coefficient maps. -/
theorem secondPageDerivedIso_inv_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (p q : ℕ) :
    (NatTrans.leftDerived (coefficientTransformation f g) p).app ((innerScalarTor f q).obj M) ≫
        (secondPageDerivedIso f N' M p q).inv =
      (secondPageDerivedIso f N M p q).inv ≫
        ((coefficientSequenceMap f g M).hom 2).f (p, q) := by
  have h := congrArg (fun a => (secondPageDerivedIso f N M p q).inv ≫ a ≫
    (secondPageDerivedIso f N' M p q).inv)
    (secondPageDerivedIso_coefficient_naturality f g M p q)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h.symm

/-- The inverse endpoint chart preserves the actual ordinary R-Tor coefficient map. -/
theorem endpointTorIso_inv_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) (n : ℕ) :
    abutmentCoefficientMap f g M n ≫ (endpointTorIso f N' M n).inv =
      (endpointTorIso f N M n).inv ≫
        partialTotalEndpointMap (coefficientBicomplexMap f g M) n := by
  have h := congrArg (fun a => (endpointTorIso f N M n).inv ≫ a ≫
    (endpointTorIso f N' M n).inv)
    (endpointTorIso_coefficient_naturality f g M n)
  simpa only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id,
    Category.comp_id] using h.symm

/-- The genuine d₂ transgression is natural on ordinary outer coefficient Tor. -/
theorem transgression_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    (NatTrans.leftDerived (coefficientTransformation f g) 2).app ((innerScalarTor f 0).obj M) ≫
        transgression f N' M =
      transgression f N M ≫
        (NatTrans.leftDerived (coefficientTransformation f g) 0).app ((innerScalarTor f 1).obj M) := by
  let τ := coefficientTransformation f g
  have s₁ : CommSq (secondPageDerivedIso f N M 2 0).inv
      ((NatTrans.leftDerived τ 2).app ((innerScalarTor f 0).obj M))
      (((coefficientSequenceMap f g M).hom 2).f (2, 0))
      (secondPageDerivedIso f N' M 2 0).inv :=
    ⟨(secondPageDerivedIso_inv_coefficient_naturality f g M 2 0).symm⟩
  have s₂ : CommSq (((spectralSequence f N M).page 2).d (2, 0) (0, 1))
      (((coefficientSequenceMap f g M).hom 2).f (2, 0))
      (((coefficientSequenceMap f g M).hom 2).f (0, 1))
      (((spectralSequence f N' M).page 2).d (2, 0) (0, 1)) :=
    ⟨(pageTwoDifferential_coefficient_naturality f g M).symm⟩
  have s₃ : CommSq (secondPageDerivedIso f N M 0 1).hom
      (((coefficientSequenceMap f g M).hom 2).f (0, 1))
      ((NatTrans.leftDerived τ 0).app ((innerScalarTor f 1).obj M))
      (secondPageDerivedIso f N' M 0 1).hom :=
    ⟨(secondPageDerivedIso_coefficient_naturality f g M 0 1).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The degree-two edge preserves ordinary R-Tor and the actual E₂ coefficient map. -/
theorem edgeTwo_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    abutmentCoefficientMap f g M 2 ≫ edgeTwo f N' M =
      edgeTwo f N M ≫
        (NatTrans.leftDerived (coefficientTransformation f g) 2).app ((innerScalarTor f 0).obj M) := by
  let φ := coefficientBicomplexMap f g M
  have s₁ : CommSq (endpointTorIso f N M 2).inv (abutmentCoefficientMap f g M 2)
      (partialTotalEndpointMap φ 2) (endpointTorIso f N' M 2).inv :=
    ⟨(endpointTorIso_inv_coefficient_naturality f g M 2).symm⟩
  have s₂ : CommSq (coefficientBicomplex f N M).partialTotalFiveTermFirst
      (partialTotalEndpointMap φ 2) (((coefficientSequenceMap f g M).hom 2).f (2, 0))
      (coefficientBicomplex f N' M).partialTotalFiveTermFirst :=
    ⟨(edgeTwo_native_coefficient_naturality f g M).symm⟩
  have s₃ : CommSq (secondPageDerivedIso f N M 2 0).hom
      (((coefficientSequenceMap f g M).hom 2).f (2, 0))
      ((NatTrans.leftDerived (coefficientTransformation f g) 2).app ((innerScalarTor f 0).obj M))
      (secondPageDerivedIso f N' M 2 0).hom :=
    ⟨(secondPageDerivedIso_coefficient_naturality f g M 2 0).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The vertical-axis edge into Tor₁ preserves the genuine coefficient maps. -/
theorem edgeOneIn_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    (NatTrans.leftDerived (coefficientTransformation f g) 0).app ((innerScalarTor f 1).obj M) ≫
        edgeOneIn f N' M =
      edgeOneIn f N M ≫ abutmentCoefficientMap f g M 1 := by
  let φ := coefficientBicomplexMap f g M
  have s₁ : CommSq (secondPageDerivedIso f N M 0 1).inv
      ((NatTrans.leftDerived (coefficientTransformation f g) 0).app ((innerScalarTor f 1).obj M))
      (((coefficientSequenceMap f g M).hom 2).f (0, 1))
      (secondPageDerivedIso f N' M 0 1).inv :=
    ⟨(secondPageDerivedIso_inv_coefficient_naturality f g M 0 1).symm⟩
  have s₂ : CommSq (coefficientBicomplex f N M).partialTotalFiveTermThird
      (((coefficientSequenceMap f g M).hom 2).f (0, 1)) (partialTotalEndpointMap φ 1)
      (coefficientBicomplex f N' M).partialTotalFiveTermThird :=
    ⟨(edgeOneIn_native_coefficient_naturality f g M).symm⟩
  have s₃ : CommSq (endpointTorIso f N M 1).hom (partialTotalEndpointMap φ 1)
      (abutmentCoefficientMap f g M 1) (endpointTorIso f N' M 1).hom :=
    ⟨(endpointTorIso_coefficient_naturality f g M 1).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

/-- The horizontal-axis edge from Tor₁ preserves the same ordinary Tor coefficient map. -/
theorem edgeOneOut_coefficient_naturality (f : R →+* S)
    {N N' : ModuleCat.{u} S} (g : N ⟶ N') (M : ModuleCat.{u} R) :
    abutmentCoefficientMap f g M 1 ≫ edgeOneOut f N' M =
      edgeOneOut f N M ≫
        (NatTrans.leftDerived (coefficientTransformation f g) 1).app ((innerScalarTor f 0).obj M) := by
  let φ := coefficientBicomplexMap f g M
  have s₁ : CommSq (endpointTorIso f N M 1).inv (abutmentCoefficientMap f g M 1)
      (partialTotalEndpointMap φ 1) (endpointTorIso f N' M 1).inv :=
    ⟨(endpointTorIso_inv_coefficient_naturality f g M 1).symm⟩
  have s₂ : CommSq (coefficientBicomplex f N M).partialTotalFiveTermLast
      (partialTotalEndpointMap φ 1) (((coefficientSequenceMap f g M).hom 2).f (1, 0))
      (coefficientBicomplex f N' M).partialTotalFiveTermLast :=
    ⟨(edgeOneOut_native_coefficient_naturality f g M).symm⟩
  have s₃ : CommSq (secondPageDerivedIso f N M 1 0).hom
      (((coefficientSequenceMap f g M).hom 2).f (1, 0))
      ((NatTrans.leftDerived (coefficientTransformation f g) 1).app ((innerScalarTor f 0).obj M))
      (secondPageDerivedIso f N' M 1 0).hom :=
    ⟨(secondPageDerivedIso_coefficient_naturality f g M 1 0).symm⟩
  exact (s₁.horiz_comp (s₂.horiz_comp s₃)).w.symm

end ModuleCat.DerivedTensor.ChangeOfRingsTor
