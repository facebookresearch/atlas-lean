/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.DerivedTensor.ChangeOfRingsTor.ThreeRing.ScalarModuleFactory
public import Mathlib.Algebra.Homology.Embedding.ExtendHomology

/-!
# Actual derived Tor total models and common-roof coherence

Extend the actual nonnegative coefficient totals by homological degree negation and apply
the native derived localization. The earned S-stage and T-stage augmentation QIs become
actual derived isomorphisms to the common original-resolution tensor complex. Their two
roofs therefore give an actual derived-model comparison, natural in module inputs and
T coefficients, with the same associativity cancellation over a third target ring.

Only the supplied derived category is required. No global unbounded replacement factory,
scalar flatness or desired output/model comparison is included among the hypotheses.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u

namespace ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing

variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [HasDerivedCategory (ModuleCat.{u} R)]

/-- Native degree-negated extension followed by derived localization of the actual chain model. -/
def chainToDerived : ChainComplex (ModuleCat.{u} R) ℕ ⥤ DerivedCategory (ModuleCat.{u} R) :=
  ComplexShape.embeddingDownNat.extendFunctor (ModuleCat.{u} R) ⋙ DerivedCategory.Q

/-- The actual native chain-to-derived operation inverts every supplied genuine chain QI. -/
theorem chainToDerived_map_isIso {K L : ChainComplex (ModuleCat.{u} R) ℕ} (ν : K ⟶ L)
    [QuasiIso ν] : IsIso ((chainToDerived (R := R)).map ν) := by
  change IsIso (DerivedCategory.Q.map (HomologicalComplex.extendMap ν ComplexShape.embeddingDownNat))
  infer_instance

/-- The actual common original-projective-resolution tensor model in the derived category. -/
def commonDerivedModel (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : DerivedCategory (ModuleCat.{u} R) :=
  (chainToDerived (R := R)).obj (commonTensorComplex f g N Q)

/-- The actual S-stage coefficient total as a derived object. -/
def stageDerivedModel (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : DerivedCategory (ModuleCat.{u} R) :=
  (chainToDerived (R := R)).obj (stageTotal f g N Q)

/-- The actual T-stage coefficient total as a derived object. -/
def targetDerivedModel (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) : DerivedCategory (ModuleCat.{u} R) :=
  (chainToDerived (R := R)).obj (targetTotal f g N Q)

/-- Native derived homology reads the actual common tensor chain model in degree n. -/
def commonDerivedHomologyIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))).obj
        (commonDerivedModel f g N Q) ≅ (commonTensorComplex f g N Q).homology n :=
  (extendedDerivedHomologyIso R n).app (commonTensorComplex f g N Q)

/-- Native derived homology retains the actual S-stage total chain readout. -/
def stageDerivedHomologyIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))).obj
        (stageDerivedModel f g N Q) ≅ (stageTotal f g N Q).homology n :=
  (extendedDerivedHomologyIso R n).app (stageTotal f g N Q)

/-- Native derived homology retains the original T-stage total chain readout. -/
def targetDerivedHomologyIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) (n : ℕ) :
    (DerivedCategory.homologyFunctor (ModuleCat.{u} R) (-(n : ℤ))).obj
        (targetDerivedModel f g N Q) ≅ (targetTotal f g N Q).homology n :=
  (extendedDerivedHomologyIso R n).app (targetTotal f g N Q)

/-- The actual S-stage augmentation becomes a derived isomorphism by its earned QI proof. -/
def stageDerivedCommonIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageDerivedModel f g N Q ≅ commonDerivedModel f g N Q := by
  letI := stageToCommonAugmentation_quasiIso f g N Q
  letI := chainToDerived_map_isIso (stageToCommonAugmentation f g N Q)
  exact asIso ((chainToDerived (R := R)).map (stageToCommonAugmentation f g N Q))

/-- The original T-stage augmentation likewise becomes an actual derived isomorphism. -/
def targetDerivedCommonIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    targetDerivedModel f g N Q ≅ commonDerivedModel f g N Q := by
  letI := targetToCommonAugmentation_quasiIso f g N Q
  letI := chainToDerived_map_isIso (targetToCommonAugmentation f g N Q)
  exact asIso ((chainToDerived (R := R)).map (targetToCommonAugmentation f g N Q))

/-- The actual two derived augmentation roofs construct the derived Tor model comparison. -/
def stageToTargetDerivedIso (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageDerivedModel f g N Q ≅ targetDerivedModel f g N Q :=
  stageDerivedCommonIso f g N Q ≪≫ (targetDerivedCommonIso f g N Q).symm

/-- The actual common derived augmentation characterizes the model comparison. -/
@[reassoc]
theorem stageToTargetDerivedIso_common (f : R →+* S) (g : S →+* T) (N : ModuleCat.{u} T)
    {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    (stageToTargetDerivedIso f g N Q).hom ≫ (targetDerivedCommonIso f g N Q).hom =
      (stageDerivedCommonIso f g N Q).hom := by
  simp only [stageToTargetDerivedIso, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The actual derived model comparison preserves every genuine projective/CE input comparison. -/
theorem stageToTargetDerivedIso_input_naturality
    {f : R →+* S} {g : S →+* T} {M M' : ModuleCat.{u} R} {k : M ⟶ M'}
    {Q : ProjectiveResolution M} {Q' : ProjectiveResolution M'}
    (d : InputComparison f g k Q Q') (N : ModuleCat.{u} T) :
    (chainToDerived (R := R)).map (stageTotalInputMap d N) ≫ (stageToTargetDerivedIso f g N Q').hom =
      (stageToTargetDerivedIso f g N Q).hom ≫ (chainToDerived (R := R)).map (targetTotalInputMap d N) := by
  let F := chainToDerived (R := R)
  have hS := congrArg F.map (stageToCommonAugmentation_input_naturality d N)
  have hT := congrArg F.map (targetToCommonAugmentation_input_naturality d N)
  simp only [Functor.map_comp] at hS hT
  apply (cancel_mono (targetDerivedCommonIso f g N Q').hom).1
  rw [Category.assoc, stageToTargetDerivedIso_common, hS,
    Category.assoc, hT, ← Category.assoc, stageToTargetDerivedIso_common]

/-- The actual derived Tor model comparison preserves arbitrary T-linear coefficient maps. -/
theorem stageToTargetDerivedIso_coefficient_naturality (f : R →+* S) (g : S →+* T)
    {N N' : ModuleCat.{u} T} (h : N ⟶ N') {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    (chainToDerived (R := R)).map (stageTotalCoefficientMap f g h Q) ≫
        (stageToTargetDerivedIso f g N' Q).hom =
      (stageToTargetDerivedIso f g N Q).hom ≫ (chainToDerived (R := R)).map (targetTotalCoefficientMap f g h Q) := by
  let F := chainToDerived (R := R)
  have hS := congrArg F.map (stageToCommonAugmentation_coefficient_naturality f g h Q)
  have hT := congrArg F.map (targetToCommonAugmentation_coefficient_naturality f g h Q)
  simp only [Functor.map_comp] at hS hT
  apply (cancel_mono (targetDerivedCommonIso f g N' Q).hom).1
  rw [Category.assoc, stageToTargetDerivedIso_common, hS,
    Category.assoc, hT, ← Category.assoc, stageToTargetDerivedIso_common]

/-- Intermediate S-stage and T-stage derived totals compare through the actual common final U model. -/
def stageToIntermediateDerivedIso (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageDerivedModel f (h.comp g) N Q ≅ stageDerivedModel (g.comp f) h N Q :=
  stageDerivedCommonIso f (h.comp g) N Q ≪≫ (stageDerivedCommonIso (g.comp f) h N Q).symm

/-- The actual three derived augmentation roofs satisfy transitivity by cancellation of the middle roof. -/
theorem stageDerivedComparison_trans (f : R →+* S) (g : S →+* T) (h : T →+* U)
    (N : ModuleCat.{u} U) {M : ModuleCat.{u} R} (Q : ProjectiveResolution M) :
    stageToIntermediateDerivedIso f g h N Q ≪≫ stageToTargetDerivedIso (g.comp f) h N Q =
      stageToTargetDerivedIso f (h.comp g) N Q := by
  apply Iso.ext
  simp only [stageToIntermediateDerivedIso, stageToTargetDerivedIso, Iso.trans_hom,
    Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc]

end ModuleCat.DerivedTensor.ChangeOfRingsTor.ThreeRing
