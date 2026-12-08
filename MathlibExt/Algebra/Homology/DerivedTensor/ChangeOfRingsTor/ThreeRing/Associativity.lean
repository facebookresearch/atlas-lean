/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.StagePageModels

/-!
# Associativity of the actual scalar and Tor model comparisons

For R→S→T→U, native scalar-extension associativity identifies the two actual paths from
the directly extended original projective complex to the three-step extension. Applying
the actual U-coefficient tensor/restriction functor retains that equality.

The S-stage, T-stage and U-stage CE totals augment by earned QIs to one original-resolution
Tor complex. Their actual common-roof comparisons therefore satisfy transitivity. The
coherence equations are consequences of the original chain comparisons and augmentations,
not supplied model-independence laws or isomorphisms of the different E2 pages.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]

/-- The actual original projective complex extended through all three scalar steps before tensoring. -/
def tripleTensorComplex (f : R →+* S) (g : S →+* T) (h : T →+* U) (N : ModuleCat.{u} U)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ((targetCoefficient f (h.comp g) N).mapHomologicalComplex (.down ℕ)).obj
    ((chainScalarExtension h).obj ((chainScalarExtension g).obj
      ((chainScalarExtension f).obj Q.complex)))

/-- First compare the outer extension, then extend the inner scalar-composition comparison. -/
def tripleTensorLeftIso (f : R →+* S) (g : S →+* T) (h : T →+* U) (N : ModuleCat.{u} U)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    commonTensorComplex f (h.comp g) N Q ≅ tripleTensorComplex f g h N Q :=
  commonToIteratedIso (g.comp f) h N Q ≪≫
    ((targetCoefficient f (h.comp g) N).mapHomologicalComplex (.down ℕ)).mapIso
      ((chainScalarExtension h).mapIso (chainScalarCompositionIso f g Q.complex))

/-- First compare the inner extension, then apply the scalar-composition comparison at its actual image. -/
def tripleTensorRightIso (f : R →+* S) (g : S →+* T) (h : T →+* U) (N : ModuleCat.{u} U)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    commonTensorComplex f (h.comp g) N Q ≅ tripleTensorComplex f g h N Q :=
  commonToIteratedIso f (h.comp g) N Q ≪≫
    ((targetCoefficient f (h.comp g) N).mapHomologicalComplex (.down ℕ)).mapIso
      (chainScalarCompositionIso g h ((chainScalarExtension f).obj Q.complex))

/-- The actual two scalar-composition paths agree after arbitrary coefficient tensoring and restriction. -/
theorem tripleTensor_assoc (f : R →+* S) (g : S →+* T) (h : T →+* U) (N : ModuleCat.{u} U)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    (tripleTensorLeftIso f g h N Q).hom = (tripleTensorRightIso f g h N Q).hom := by
  have hk := congrArg ((targetCoefficient f (h.comp g) N).mapHomologicalComplex (.down ℕ)).map
    (chainScalarComposition_assoc f g h Q.complex)
  simpa only [tripleTensorLeftIso, tripleTensorRightIso, commonToIteratedIso,
    Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp] using hk

/-- The same actual comparison gives equality of the coefficient homology maps in every degree. -/
theorem tripleTensor_homology_assoc (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    HomologicalComplex.homologyMap (tripleTensorLeftIso f g h N Q).hom n =
      HomologicalComplex.homologyMap (tripleTensorRightIso f g h N Q).hom n :=
  congrArg (fun ν => HomologicalComplex.homologyMap ν n) (tripleTensor_assoc f g h N Q)

/-- Actual S-stage and T-stage coefficient totals compare through the same final U-valued scalar map. -/
def stageToIntermediateHomologyIso (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageTotal f (h.comp g) N Q).homology n ≅ (stageTotal (g.comp f) h N Q).homology n := by
  letI := stageToCommonAugmentation_quasiIso f (h.comp g) N Q
  letI := stageToCommonAugmentation_quasiIso (g.comp f) h N Q
  exact asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation f (h.comp g) N Q) n) ≪≫
    (asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation (g.comp f) h N Q) n)).symm

/-- The intermediate-stage comparison retains its actual common augmentation map. -/
@[reassoc]
theorem stageToIntermediateHomologyIso_common (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageToIntermediateHomologyIso f g h N Q n).hom ≫
        HomologicalComplex.homologyMap (stageToCommonAugmentation (g.comp f) h N Q) n =
      HomologicalComplex.homologyMap (stageToCommonAugmentation f (h.comp g) N Q) n := by
  letI := stageToCommonAugmentation_quasiIso f (h.comp g) N Q
  letI := stageToCommonAugmentation_quasiIso (g.comp f) h N Q
  change (asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation f (h.comp g) N Q) n)).hom ≫
    (asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation (g.comp f) h N Q) n)).inv ≫
      (asIso (HomologicalComplex.homologyMap (stageToCommonAugmentation (g.comp f) h N Q) n)).hom = _
  rw [Iso.inv_hom_id, Category.comp_id]

/-- The actual S→T→U roof comparisons compose to the direct S→U comparison.
This is earned cancellation of the intermediate actual augmentation, not a coherence input. -/
theorem stageHomologyComparison_trans (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    stageToIntermediateHomologyIso f g h N Q n ≪≫
        stageToTargetHomologyIso (g.comp f) h N Q n =
      stageToTargetHomologyIso f (h.comp g) N Q n := by
  letI := stageToCommonAugmentation_quasiIso f (h.comp g) N Q
  letI := stageToCommonAugmentation_quasiIso (g.comp f) h N Q
  letI := targetToCommonAugmentation_quasiIso (g.comp f) h N Q
  apply Iso.ext
  simp only [stageToIntermediateHomologyIso, stageToTargetHomologyIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

/-- The three-stage comparison preserves the independently earned ordinary final R-Tor readout. -/
theorem stageToIntermediateHomologyIso_Tor (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (stageToIntermediateHomologyIso f g h N Q n).hom ≫
        (stageHomologyTorIso (g.comp f) h N Q n).hom =
      (stageHomologyTorIso f (h.comp g) N Q n).hom := by
  change _ ≫ (_ ≫ (commonTensorTorIso (g.comp f) h N Q n).hom) =
    _ ≫ (commonTensorTorIso f (h.comp g) N Q n).hom
  rw [← Category.assoc, stageToIntermediateHomologyIso_common]

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
