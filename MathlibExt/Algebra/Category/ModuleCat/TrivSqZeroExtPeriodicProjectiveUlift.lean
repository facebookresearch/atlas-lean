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
# Universe lift of the periodic residue resolution

For a commutative ring `k : Type u` and a universe `v`, the module universe-lift functor
sends the periodic resolution of the `TrivSqZeroExt k k` residue to `ModuleCat.{max u v}`.
It maps epsilon multiplication and the first-coordinate augmentation componentwise.

The functor preserves exactness and projective objects, so
`Functor.mapProjectiveResolution` gives a resolution of the lifted residue. Its terms are
lifts of the rank-one free regular module. The component formulas describe the lifted
scalar action, augmentation and differential; coefficient modules may already inhabit the
larger universe.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "D" => TrivSqZeroExt k k
local notation "F" => ModuleCat.uliftFunctor.{v, u} D

/-- The residue module lifted to the carrier universe `max u v`. -/
abbrev residueULift : ModuleCat.{max u v} D := F.obj (residue k)

/-- The regular dual-number module lifted to the carrier universe `max u v`. -/
abbrev regularULift : ModuleCat.{max u v} D := F.obj (regular k)

@[simp]
theorem regularULift_smul (r a : D) :
    r • (ULift.up a : regularULift.{u, v} k) = ULift.up (r * a) := rfl

@[simp]
theorem residueULift_smul (r : D) (a : k) :
    r • (ULift.up a : residueULift.{u, v} k) = ULift.up (r.fst * a) := rfl

/-- Epsilon acts by zero on the lifted residue module. -/
@[simp]
theorem residueULift_epsilon_smul (a : k) :
    (TrivSqZeroExt.inr (1 : k) : D) • (ULift.up a : residueULift.{u, v} k) = 0 := by
  rw [residueULift_smul]
  simp only [TrivSqZeroExt.fst_inr, zero_mul]
  rfl

/-- Epsilon multiplication mapped by the module universe-lift functor. -/
def differentialULift : regularULift.{u, v} k ⟶ regularULift.{u, v} k :=
  F.map (differential k)

@[simp]
theorem differentialULift_apply (r : D) :
    differentialULift.{u, v} k (ULift.up r) = ULift.up (TrivSqZeroExt.inr r.fst) := by
  change ULift.up (differential k r) = ULift.up (TrivSqZeroExt.inr r.fst)
  rw [differential_apply]

/-- The first-coordinate quotient mapped by the module universe-lift functor. -/
def quotientAugmentationULift : regularULift.{u, v} k ⟶ residueULift.{u, v} k :=
  F.map (quotientAugmentation k)

@[simp]
theorem quotientAugmentationULift_apply (r : D) :
    quotientAugmentationULift.{u, v} k (ULift.up r) = ULift.up r.fst := rfl

/-- Every lifted residue element has a preimage under the lifted quotient augmentation. -/
theorem quotientAugmentationULift_surjective :
    Function.Surjective (quotientAugmentationULift.{u, v} k) := by
  intro a
  cases a with
  | up a => exact ⟨ULift.up (TrivSqZeroExt.inl a), rfl⟩

/-- The lifted quotient augmentation is an epimorphism. -/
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

/-- Consecutive lifted epsilon differentials form an exact pair. -/
theorem differentialULift_exact :
    (ShortComplex.mk (differentialULift.{u, v} k) (differentialULift.{u, v} k)
      (differentialULift_comp_differentialULift k)).Exact := by
  change ((ShortComplex.mk (differential k) (differential k)
    (differential_comp_differential k)).map F).Exact
  exact ModuleCat.uliftFunctor_map_exact D _ (differential_exact k)

/-- The lifted epsilon differential and quotient augmentation form an exact pair. -/
theorem quotientAugmentationULift_exact :
    (ShortComplex.mk (differentialULift.{u, v} k) (quotientAugmentationULift.{u, v} k)
      (differentialULift_comp_quotientAugmentationULift k)).Exact := by
  change ((ShortComplex.mk (differential k) (quotientAugmentation k)
    (differential_comp_quotientAugmentation k)).map F).Exact
  exact ModuleCat.uliftFunctor_map_exact D _ (quotientAugmentation_exact k)

/-- The projective resolution obtained by mapping the periodic residue resolution along the
module universe-lift functor. -/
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

/-- Each term of the lifted periodic resolution is projective. -/
theorem projectiveResolutionULift_projective (n : ℕ) :
    Projective ((projectiveResolutionULift.{u, v} k).complex.X n) :=
  (projectiveResolutionULift.{u, v} k).projective n

/-- The augmentation of the lifted resolution is the mapped augmentation of the periodic
resolution. -/
theorem projectiveResolutionULift_π :
    (projectiveResolutionULift.{u, v} k).π =
      (F.mapHomologicalComplex (.down ℕ)).map (augmentation k) ≫
        (HomologicalComplex.singleMapHomologicalComplex F (.down ℕ) 0).hom.app (residue k) := rfl

/-- The degree-zero augmentation component is the lifted quotient map. -/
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

/-- The lifted quotient augmentation sends each lifted pair to its first coordinate. -/
@[simp]
theorem projectiveResolutionULift_π_apply (r : D) :
    (projectiveResolutionULift.{u, v} k).π.f 0 (ULift.up r) = ULift.up r.fst := by
  rw [projectiveResolutionULift_π_f_zero, quotientAugmentationULift_apply]

/-- The augmentation of the lifted projective resolution is a quasi-isomorphism. -/
theorem projectiveResolutionULift_quasiIso : QuasiIso (projectiveResolutionULift.{u, v} k).π :=
  (projectiveResolutionULift.{u, v} k).quasiIso

end ModuleCat.TrivSqZeroExtPeriodic
