/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtPeriodicProjectiveResolution
public import Mathlib.Algebra.Category.ModuleCat.Ulift
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-!
# The original regular periodic projective resolution in an independent universe

For any commutative ring `k`, the original regular resolution of the
`TrivSqZeroExt k k` residue is lifted by the native module universe-lift
functor. Only its source and regular projective terms are lifted. The
original epsilon multiplication and first-coordinate augmentation are
mapped by that same native functor.

Native universe lift preserves exactness and projective objects, so the
existing `Functor.mapProjectiveResolution` supplies the whole lifted
resolution. Its terms remain the native lifts of the rank-one free regular
module. The formulas below retain the original scalar actions and actual
component maps. No field, nontriviality, bound on the new universe or
expected projective-resolution premise is used. Target coefficient modules
are not lifted or changed by this construction.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "D" => TrivSqZeroExt k k
local notation "F" => ModuleCat.uliftFunctor.{v, u} D

/-- The native lift of the original small residue source. -/
abbrev residueULift : ModuleCat.{max u v} D := F.obj (residue k)

/-- Each term is the native lift of the original regular module. -/
abbrev regularULift : ModuleCat.{max u v} D := F.obj (regular k)

@[simp]
theorem regularULift_smul (r a : D) :
    r • (ULift.up a : regularULift.{u, v} k) = ULift.up (r * a) := rfl

@[simp]
theorem residueULift_smul (r : D) (a : k) :
    r • (ULift.up a : residueULift.{u, v} k) = ULift.up (r.fst * a) := rfl

/-- The lifted original residue source has the same zero epsilon action. -/
@[simp]
theorem residueULift_epsilon_smul (a : k) :
    (TrivSqZeroExt.inr (1 : k) : D) • (ULift.up a : residueULift.{u, v} k) = 0 := by
  rw [residueULift_smul]
  simp only [TrivSqZeroExt.fst_inr, zero_mul]
  rfl

/-- The epsilon operator is the original regular-module differential
mapped by the native lift functor. -/
def differentialULift : regularULift.{u, v} k ⟶ regularULift.{u, v} k :=
  F.map (differential k)

@[simp]
theorem differentialULift_apply (r : D) :
    differentialULift.{u, v} k (ULift.up r) = ULift.up (TrivSqZeroExt.inr r.fst) := by
  change ULift.up (differential k r) = ULift.up (TrivSqZeroExt.inr r.fst)
  rw [differential_apply]

/-- The quotient is the same original first-coordinate map under lift. -/
def quotientAugmentationULift : regularULift.{u, v} k ⟶ residueULift.{u, v} k :=
  F.map (quotientAugmentation k)

@[simp]
theorem quotientAugmentationULift_apply (r : D) :
    quotientAugmentationULift.{u, v} k (ULift.up r) = ULift.up r.fst := rfl

/-- Every lifted residue value has its original first-coordinate preimage. -/
theorem quotientAugmentationULift_surjective :
    Function.Surjective (quotientAugmentationULift.{u, v} k) := by
  intro a
  cases a with
  | up a => exact ⟨ULift.up (TrivSqZeroExt.inl a), rfl⟩

/-- The lifted quotient remains an epimorphism from its actual preimages. -/
instance quotientAugmentationULift_epi : Epi (quotientAugmentationULift.{u, v} k) :=
  (ModuleCat.epi_iff_surjective _).2 (quotientAugmentationULift_surjective k)

@[reassoc (attr := simp)]
theorem differentialULift_comp_differentialULift :
    differentialULift.{u, v} k ≫ differentialULift.{u, v} k = 0 := by
  rw [differentialULift, ← F.map_comp, differential_comp_differential, F.map_zero]

@[reassoc (attr := simp)]
theorem differentialULift_comp_quotientAugmentationULift :
    differentialULift.{u, v} k ≫ quotientAugmentationULift.{u, v} k = 0 := by
  rw [differentialULift, quotientAugmentationULift, ← F.map_comp,
    differential_comp_quotientAugmentation, F.map_zero]

/-- Native exact universe-lift transport preserves the same original
image/kernel equality of the epsilon differential. -/
theorem differentialULift_exact :
    (ShortComplex.mk (differentialULift.{u, v} k) (differentialULift.{u, v} k)
      (differentialULift_comp_differentialULift k)).Exact := by
  change ((ShortComplex.mk (differential k) (differential k)
    (differential_comp_differential k)).map F).Exact
  exact ModuleCat.uliftFunctor_map_exact D _ (differential_exact k)

/-- The original quotient-augmentation exactness is preserved by the same
native lift, without rebuilding a resolution or assuming exactness. -/
theorem quotientAugmentationULift_exact :
    (ShortComplex.mk (differentialULift.{u, v} k) (quotientAugmentationULift.{u, v} k)
      (differentialULift_comp_quotientAugmentationULift k)).Exact := by
  change ((ShortComplex.mk (differential k) (quotientAugmentation k)
    (differential_comp_quotientAugmentation k)).map F).Exact
  exact ModuleCat.uliftFunctor_map_exact D _ (quotientAugmentation_exact k)

/-- The entire original resolution is mapped by the native resolution
transport. Projectivity, homology and quasi-isomorphism are carried by
native preservation instances, not supplied as outcomes. -/
def projectiveResolutionULift : ProjectiveResolution (residueULift.{u, v} k) :=
  F.mapProjectiveResolution (projectiveResolution k)

@[simp]
theorem projectiveResolutionULift_X (n : ℕ) :
    (projectiveResolutionULift.{u, v} k).complex.X n = regularULift.{u, v} k := rfl

@[simp]
theorem projectiveResolutionULift_d (n : ℕ) :
    (projectiveResolutionULift.{u, v} k).complex.d (n + 1) n = differentialULift.{u, v} k := by
  change F.map ((complex k).d (n + 1) n) = F.map (differential k)
  rw [complex_d]

/-- Term projectivity comes from the actual rank-one regular source
and the native lift's preservation of projective objects. -/
theorem projectiveResolutionULift_projective (n : ℕ) :
    Projective ((projectiveResolutionULift.{u, v} k).complex.X n) :=
  (projectiveResolutionULift.{u, v} k).projective n

/-- The mapped record keeps the native whole augmentation map to the
single complex of the lifted original residue source. -/
theorem projectiveResolutionULift_π :
    (projectiveResolutionULift.{u, v} k).π =
      (F.mapHomologicalComplex (.down ℕ)).map (augmentation k) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app (residue k) := rfl

/-- Its degree-zero component is the same lifted original quotient map. -/
@[simp]
theorem projectiveResolutionULift_π_f_zero :
    (projectiveResolutionULift.{u, v} k).π.f 0 = quotientAugmentationULift.{u, v} k := by
  rw [projectiveResolutionULift_π, HomologicalComplex.comp_f,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self]
  change F.map ((augmentation k).f 0) ≫
      F.map (singleObjXSelf (.down ℕ) 0 (residue k)).hom ≫
      (singleObjXSelf (.down ℕ) 0 (F.obj (residue k))).inv = F.map (quotientAugmentation k)
  rw [augmentation_f_zero]
  change F.map (quotientAugmentation k) ≫ F.map (𝟙 (residue k)) ≫
      (𝟙 (residueULift.{u, v} k)) = F.map (quotientAugmentation k)
  simp only [F.map_id, Category.comp_id]

/-- The original quotient formula is preserved on every actual lifted value. -/
@[simp]
theorem projectiveResolutionULift_π_apply (r : D) :
    (projectiveResolutionULift.{u, v} k).π.f 0 (ULift.up r) = ULift.up r.fst := by
  rw [projectiveResolutionULift_π_f_zero, quotientAugmentationULift_apply]

/-- No new quasi-isomorphism input: this is the mapped original record's field. -/
theorem projectiveResolutionULift_quasiIso : QuasiIso (projectiveResolutionULift.{u, v} k).π :=
  (projectiveResolutionULift.{u, v} k).quasiIso

end ModuleCat.TrivSqZeroExtPeriodic
