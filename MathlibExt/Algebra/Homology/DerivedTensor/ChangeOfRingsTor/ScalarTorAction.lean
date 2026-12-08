/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.CartanEilenbergModel

/-!
# The actual S action on scalar-extension Tor and the two E₂ axes

Scalar extension's ordinary left-derived value is genuinely an S module. Exact restriction
and the earned unit-tensor balanced comparison identify its underlying R module with
ordinary Tor^R_q(S,M). Thus the inner object of the outer S-Tor functor has its actual
S-coefficient action, rather than an action inferred from an R-valued Tor object.

Degree-zero computation of the two actual right-exact functors gives the horizontal and
vertical E₂ axes. For the regular S coefficient, the vertical axis is the restriction of
the actual S-module inner Tor. These identifications assume neither S-flatness nor a
desired E₂ isomorphism, and they use the original derived and balanced constructors.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor

variable {R S : Type u} [CommRing R] [CommRing S]

/-- Forgetting the actual scalar-extension S action gives ordinary R tensor with S. -/
def scalarExtensionUnderlyingIso (f : R →+* S) :
    scalarExtension f ⋙ ModuleCat.restrictScalars f ≅
      (curriedTensor (ModuleCat.{u} R)).obj
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S))) :=
  (isoWhiskerLeft (scalarExtension f) (coefficientUnitIso f)).symm ≪≫
    ordinaryCompositeIso f (𝟙_ (ModuleCat.{u} S))

/-- The S-valued inner Tor, after exact restriction, computes ordinary Tor^R_q(S,-).
The S action is retained on innerScalarTor before the outer S-Tor is formed. -/
def innerScalarTorUnderlyingIso (f : R →+* S) (q : ℕ) :
    innerScalarTor f q ⋙ ModuleCat.restrictScalars f ≅
      (((curriedTensor (ModuleCat.{u} R)).obj
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))).leftDerived q) := by
  letI := scalarExtension_additive f
  letI := BaseChange.restrictModules_preservesHomology.{u, u, 0} f
  exact (scalarExtension f).leftDerivedCompIsoOfPreservesHomology (ModuleCat.restrictScalars f) q ≪≫
    NatIso.leftDerived (scalarExtensionUnderlyingIso f) q

/-- The underlying ordinary inner-Tor computation respects every actual module map. -/
theorem innerScalarTorUnderlyingIso_naturality (f : R →+* S) (q : ℕ)
    {M M' : ModuleCat.{u} R} (g : M ⟶ M') :
    (ModuleCat.restrictScalars f).map ((innerScalarTor f q).map g) ≫
        (innerScalarTorUnderlyingIso f q).hom.app M' =
      (innerScalarTorUnderlyingIso f q).hom.app M ≫
        (((curriedTensor (ModuleCat.{u} R)).obj
          ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))).leftDerived q).map g :=
  (innerScalarTorUnderlyingIso f q).hom.naturality g

/-- The actual inner degree-zero Tor is scalar extension, by its native right-exact computation. -/
def innerScalarTorZeroIso (f : R →+* S) : innerScalarTor f 0 ≅ scalarExtension f := by
  letI := scalarExtension_additive f
  letI := scalarExtension_preservesFiniteColimits f
  exact (scalarExtension f).leftDerivedZeroIsoSelf

/-- The actual outer degree-zero Tor is tensor followed by exact restriction. -/
def outerCoefficientTorZeroIso (f : R →+* S) (N : ModuleCat.{u} S) :
    outerCoefficientTor f N 0 ≅ coefficientTensor f N := by
  letI := coefficientTensor_preservesFiniteColimits f N
  exact (coefficientTensor f N).leftDerivedZeroIsoSelf

/-- The actual horizontal E₂ axis is outer Tor of the ordinary scalar-extension module. -/
def secondPageHorizontalAxisIso (f : R →+* S) (N : ModuleCat.{u} S)
    (M : ModuleCat.{u} R) (p : ℕ) :
    ((spectralSequence f N M).page 2).X (p, 0) ≅
      (outerCoefficientTor f N p).obj ((scalarExtension f).obj M) :=
  secondPageDerivedIso f N M p 0 ≪≫
    (outerCoefficientTor f N p).mapIso ((innerScalarTorZeroIso f).app M)

/-- The actual vertical E₂ axis is ordinary tensor of N with the genuine S-valued inner Tor. -/
def secondPageVerticalAxisIso (f : R →+* S) (N : ModuleCat.{u} S)
    (M : ModuleCat.{u} R) (q : ℕ) :
    ((spectralSequence f N M).page 2).X (0, q) ≅
      (coefficientTensor f N).obj ((innerScalarTor f q).obj M) :=
  secondPageDerivedIso f N M 0 q ≪≫ (outerCoefficientTorZeroIso f N).app _

/-- For the regular S coefficient the vertical axis is the actual restricted inner Tor module. -/
def regularCoefficientVerticalAxisIso (f : R →+* S) (M : ModuleCat.{u} R) (q : ℕ) :
    ((spectralSequence f (𝟙_ (ModuleCat.{u} S)) M).page 2).X (0, q) ≅
      (ModuleCat.restrictScalars f).obj ((innerScalarTor f q).obj M) :=
  secondPageVerticalAxisIso f (𝟙_ (ModuleCat.{u} S)) M q ≪≫ (coefficientUnitIso f).app _

/-- With the regular coefficient the vertical E₂ axis computes ordinary Tor^R_q(S,M),
through its independently earned S-action and exact restriction comparison. -/
def regularCoefficientVerticalOrdinaryTorIso (f : R →+* S) (M : ModuleCat.{u} R) (q : ℕ) :
    ((spectralSequence f (𝟙_ (ModuleCat.{u} S)) M).page 2).X (0, q) ≅
      ((((curriedTensor (ModuleCat.{u} R)).obj
        ((ModuleCat.restrictScalars f).obj (𝟙_ (ModuleCat.{u} S)))).leftDerived q).obj M) :=
  regularCoefficientVerticalAxisIso f M q ≪≫ (innerScalarTorUnderlyingIso f q).app M

end ModuleCat.DerivedTensor.ChangeOfRingsTor
