/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.CommonTensorComplex
public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.MappedAugmentationCoefficient

/-!
# Two actual three-ring CE totals over one original projective Tor complex

Resolve the actual S-valued scalar image of the original projective resolution by the
existing normalized CE constructor. Extend its coefficients to T, tensor with N and
restrict to R. Every original S term is projective, so the existing acyclic-column theorem
proves that this coefficient total augments by a QI to the iterated actual tensor complex.
Native scalar composition identifies that complex with the direct common Tor complex.

The T-stage CE total likewise augments by a QI to the same common complex. The two actual
augmentation roofs therefore give their ordinary Tor and total-homology comparisons.
Neither scalar map is assumed flat. The two change-of-rings E2 pages are not identified:
only the actual total models and abutments receive the earned common-complex comparison.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits HomologicalComplex₂

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]

/-- Actual scalar image of a supplied genuine projective resolution. -/
def scalarInput (f : R →+* S) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    ChainComplex (ModuleCat.{u} S) ℕ := (chainScalarExtension f).obj Q.complex

/-- The existing normalized CE resolution of the actual scalar input complex. -/
def scalarCE (f : R →+* S) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    HomologicalComplex.CartanEilenbergResolution (scalarInput f Q) :=
  HomologicalComplex.CartanEilenbergResolution.ofNormalized _

/-- The S-stage actual coefficient bicomplex through T. -/
def stageBicomplex (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    HomologicalComplex₂ (ModuleCat.{u} R) (.down ℕ) (.down ℕ) :=
  (((stageCoefficient f g N).mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
    (scalarCE f Q).bicomplex

/-- The actual T-stage coefficient bicomplex for the composite scalar map. -/
def targetBicomplex (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    HomologicalComplex₂ (ModuleCat.{u} R) (.down ℕ) (.down ℕ) :=
  (((targetCoefficient f g N).mapHomologicalComplex (.down ℕ)).mapHomologicalComplex (.down ℕ)).obj
    (scalarCE (g.comp f) Q).bicomplex

/-- The native S-stage coefficient total. -/
abbrev stageTotal (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) := (stageBicomplex f g N Q).total (.down ℕ)

/-- The native T-stage coefficient total. -/
abbrev targetTotal (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) := (targetBicomplex f g N Q).total (.down ℕ)

/-- The original S-stage mapped augmentation, with only the native composite-complex coordinate. -/
def stageToIteratedAugmentation (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageTotal f g N Q ⟶ iteratedTensorComplex f g N Q := by
  letI := scalarExtension_additive g
  let χ := Functor.mapHomologicalComplexCompIso
    (Iso.refl (scalarExtension g ⋙ targetCoefficient f g N)) (.down ℕ)
  exact (scalarCE f Q).mappedTotalAugmentation (stageCoefficient f g N) ≫
    (χ.app (scalarInput f Q)).inv

/-- The actual S-stage coefficient total augments to the common original-resolution tensor model. -/
def stageToCommonAugmentation (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageTotal f g N Q ⟶ commonTensorComplex f g N Q :=
  stageToIteratedAugmentation f g N Q ≫ (commonToIteratedIso f g N Q).inv

/-- The original T-stage mapped total augmentation has exactly the same common target. -/
def targetToCommonAugmentation (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    targetTotal f g N Q ⟶ commonTensorComplex f g N Q :=
  (scalarCE (g.comp f) Q).mappedTotalAugmentation (targetCoefficient f g N)

/-- Every original S term is projective, so it meets the actual three-ring coefficient acyclicity condition. -/
theorem stageInput_acyclic (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (j n : ℕ) :
    IsZero (((stageCoefficient f g N).leftDerived (n + 1)).obj ((scalarInput f Q).X j)) := by
  letI := scalarExtension_projective f (Q.complex.X j)
  exact stageCoefficient_projective_acyclic f g N ((scalarInput f Q).X j) n

/-- The existing column-collapse theorem earns the S-stage QI, directly for the actual
composite coefficient functor; no tensor-preservation-of-every-QI assumption is used. -/
theorem stageToCommonAugmentation_quasiIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    QuasiIso (stageToCommonAugmentation f g N Q) := by
  letI := stageCoefficient_preservesFiniteColimits f g N
  letI := (scalarCE f Q).mappedTotalAugmentation_quasiIso (stageCoefficient f g N)
    (stageInput_acyclic f g N Q)
  dsimp only [stageToCommonAugmentation, stageToIteratedAugmentation]
  infer_instance

/-- The T-stage QI is earned from actual projectivity of the directly extended original terms. -/
theorem targetToCommonAugmentation_quasiIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    QuasiIso (targetToCommonAugmentation f g N Q) := by
  letI := coefficientTensor_preservesFiniteColimits (g.comp f) N
  exact (scalarCE (g.comp f) Q).mappedTotalAugmentation_quasiIso (targetCoefficient f g N)
    (fun j n => by
      letI := composite_term_projective f g M Q j
      exact (targetCoefficient f g N).isZero_leftDerived_obj_projective_succ n _)

/-- The actual S-stage total computes ordinary R-Tor through its earned common augmentation. -/
def stageHomologyTorIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageTotal f g N Q).homology n ≅ abutment (g.comp f) N M n := by
  letI := stageToCommonAugmentation_quasiIso f g N Q
  exact asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation f g N Q) n) ≪≫
    commonTensorTorIso f g N Q n

/-- The actual T-stage total computes the same ordinary R-Tor through its original augmentation. -/
def targetHomologyTorIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (targetTotal f g N Q).homology n ≅ abutment (g.comp f) N M n := by
  letI := targetToCommonAugmentation_quasiIso f g N Q
  exact asIso (HomologicalComplex.homologyMap (targetToCommonAugmentation f g N Q) n) ≪≫
    commonTensorTorIso f g N Q n

/-- The two actual augmentation roofs give the canonical total-homology comparison. -/
def stageToTargetHomologyIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageTotal f g N Q).homology n ≅ (targetTotal f g N Q).homology n := by
  letI := stageToCommonAugmentation_quasiIso f g N Q
  letI := targetToCommonAugmentation_quasiIso f g N Q
  exact asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation f g N Q) n) ≪≫
    (asIso (HomologicalComplex.homologyMap (targetToCommonAugmentation f g N Q) n)).symm

/-- The common augmentation characterizes the actual comparison, rather than being a supplied law. -/
@[reassoc]
theorem stageToTargetHomologyIso_common (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageToTargetHomologyIso f g N Q n).hom ≫
        HomologicalComplex.homologyMap (targetToCommonAugmentation f g N Q) n =
      HomologicalComplex.homologyMap (stageToCommonAugmentation f g N Q) n := by
  letI := stageToCommonAugmentation_quasiIso f g N Q
  letI := targetToCommonAugmentation_quasiIso f g N Q
  change (asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation f g N Q) n)).hom ≫
    (asIso (HomologicalComplex.homologyMap (targetToCommonAugmentation f g N Q) n)).inv ≫
      (asIso (HomologicalComplex.homologyMap (targetToCommonAugmentation f g N Q) n)).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

/-- The comparison retains the independently earned ordinary Tor readout. -/
theorem stageToTargetHomologyIso_Tor (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageToTargetHomologyIso f g N Q n).hom ≫ (targetHomologyTorIso f g N Q n).hom =
      (stageHomologyTorIso f g N Q n).hom := by
  letI := stageToCommonAugmentation_quasiIso f g N Q
  letI := targetToCommonAugmentation_quasiIso f g N Q
  change _ ≫ (_ ≫ (commonTensorTorIso f g N Q n).hom) = _ ≫ (commonTensorTorIso f g N Q n).hom
  rw [← Category.assoc, stageToTargetHomologyIso_common]

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
