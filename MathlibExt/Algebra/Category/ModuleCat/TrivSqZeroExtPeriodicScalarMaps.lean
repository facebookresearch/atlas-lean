/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtPeriodicProjectiveUlift

/-!
# Scalar maps of the periodic residue resolution

For a commutative ring `k` and `c : k`, multiplication by `algebraMap k (TrivSqZeroExt k
k) c` defines an endomorphism of every regular term of the epsilon resolution. These maps
commute with its differentials and the first-coordinate quotient augmentation.

The scalar endomorphisms assemble into maps of projective resolutions, preserving identity
and multiplication of scalars. The module universe-lift functor gives their counterparts
in an independent carrier universe, together with the component formulas and augmentation
squares.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "D" => TrivSqZeroExt k k
local notation "F" => ModuleCat.uliftFunctor.{v, u} D

/-- Multiplication by a base-ring scalar on the regular dual-number module. -/
def scalarRegularMap (c : k) : regular k ⟶ regular k :=
  ModuleCat.ofHom ((algebraMap k D c) • (LinearMap.id : D →ₗ[D] D))

@[simp]
theorem scalarRegularMap_apply (c : k) (r : D) :
    scalarRegularMap k c r = algebraMap k D c * r := rfl

/-- A scalar endomorphism takes the regular-module generator one to that scalar. -/
@[simp]
theorem scalarRegularMap_apply_one (c : k) :
    scalarRegularMap k c (1 : D) = algebraMap k D c := by
  rw [scalarRegularMap_apply, mul_one]

/-- Multiplication by a base-ring scalar on the residue module. -/
def scalarResidueMap (c : k) : residue k ⟶ residue k :=
  ModuleCat.ofHom ((algebraMap k D c) • (LinearMap.id : residue k →ₗ[D] residue k))

@[simp]
theorem scalarResidueMap_apply (c a : k) : scalarResidueMap k c a = c * a := by
  change (algebraMap k D c).fst * a = c * a
  simp only [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]

/-- The quotient augmentation commutes with scalar multiplication on regular and residue modules. -/
@[reassoc]
theorem scalarRegularMap_quotientAugmentation (c : k) :
    scalarRegularMap k c ≫ quotientAugmentation k =
      quotientAugmentation k ≫ scalarResidueMap k c := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change quotientAugmentation k (algebraMap k D c • r) =
    algebraMap k D c • quotientAugmentation k r
  exact (quotientAugmentation k).hom.map_smul _ _

@[simp]
theorem scalarRegularMap_one : scalarRegularMap k 1 = 𝟙 (regular k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change algebraMap k D 1 • r = r
  rw [map_one, one_smul]

@[simp]
theorem scalarResidueMap_one : scalarResidueMap k 1 = 𝟙 (residue k) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change algebraMap k D 1 • (a : residue k) = a
  rw [map_one, one_smul]

/-- Composing regular-module scalar maps corresponds to multiplying their scalars. -/
theorem scalarRegularMap_mul (c d : k) :
    scalarRegularMap k (c * d) = scalarRegularMap k c ≫ scalarRegularMap k d := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change algebraMap k D (c * d) • r = algebraMap k D d • (algebraMap k D c • r)
  rw [map_mul, ← mul_smul, mul_comm (algebraMap k D c) (algebraMap k D d)]

theorem scalarResidueMap_mul (c d : k) :
    scalarResidueMap k (c * d) = scalarResidueMap k c ≫ scalarResidueMap k d := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro a
  change algebraMap k D (c * d) • (a : residue k) =
    algebraMap k D d • (algebraMap k D c • a)
  rw [map_mul, ← mul_smul, mul_comm (algebraMap k D c) (algebraMap k D d)]

/-- The scalar endomorphism of the periodic complex, acting by the given scalar in every term. -/
def scalarComplexMap (c : k) : complex k ⟶ complex k where
  f _ := scalarRegularMap k c
  comm' i j _ := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change (complex k).d i j (algebraMap k D c • r) =
      algebraMap k D c • (complex k).d i j r
    exact ((complex k).d i j).hom.map_smul _ _

@[simp]
theorem scalarComplexMap_f (c : k) (n : ℕ) :
    (scalarComplexMap k c).f n = scalarRegularMap k c := rfl

@[simp]
theorem scalarComplexMap_one : scalarComplexMap k 1 = 𝟙 (complex k) := by
  apply HomologicalComplex.hom_ext
  intro n
  exact scalarRegularMap_one k

theorem scalarComplexMap_mul (c d : k) :
    scalarComplexMap k (c * d) = scalarComplexMap k c ≫ scalarComplexMap k d := by
  apply HomologicalComplex.hom_ext
  intro n
  exact scalarRegularMap_mul k c d

/-- The scalar chain map as a morphism of projective resolutions. -/
def scalarResolutionHom (c : k) :
    ProjectiveResolution.Hom (projectiveResolution k) (projectiveResolution k)
      (scalarResidueMap k c) where
  hom := scalarComplexMap k c
  hom_f_zero_comp_π_f_zero := by
    change scalarRegularMap k c ≫ (augmentation k).f 0 =
      (augmentation k).f 0 ≫ ((ChainComplex.single₀ _).map (scalarResidueMap k c)).f 0
    rw [augmentation_f_zero, ChainComplex.single₀_map_f_zero]
    exact scalarRegularMap_quotientAugmentation k c

/-- The scalar chain map commutes with the augmentation of the periodic resolution. -/
@[reassoc]
theorem scalarComplexMap_augmentation (c : k) :
    scalarComplexMap k c ≫ augmentation k =
      augmentation k ≫ (ChainComplex.single₀ _).map (scalarResidueMap k c) :=
  (scalarResolutionHom k c).hom_comp_π

/-- The regular-module scalar map transported by the universe-lift functor. -/
def scalarRegularMapULift (c : k) : regularULift.{u, v} k ⟶ regularULift.{u, v} k :=
  F.map (scalarRegularMap k c)

@[simp]
theorem scalarRegularMapULift_one : scalarRegularMapULift.{u, v} k 1 = 𝟙 (regularULift.{u, v} k) := by
  rw [scalarRegularMapULift, scalarRegularMap_one, F.map_id]

theorem scalarRegularMapULift_mul (c d : k) :
    scalarRegularMapULift.{u, v} k (c * d) =
      scalarRegularMapULift.{u, v} k c ≫ scalarRegularMapULift.{u, v} k d := by
  simp only [scalarRegularMapULift, scalarRegularMap_mul, F.map_comp]

/-- The residue-module scalar map transported by the universe-lift functor. -/
def scalarResidueMapULift (c : k) : residueULift.{u, v} k ⟶ residueULift.{u, v} k :=
  F.map (scalarResidueMap k c)

@[simp]
theorem scalarRegularMapULift_apply (c : k) (r : D) :
    scalarRegularMapULift.{u, v} k c (ULift.up r) = ULift.up (algebraMap k D c * r) := by
  change ULift.up (scalarRegularMap k c r) = ULift.up (algebraMap k D c * r)
  rw [scalarRegularMap_apply]

/-- A lifted scalar endomorphism takes the lifted generator one to the lifted scalar. -/
@[simp]
theorem scalarRegularMapULift_apply_one (c : k) :
    scalarRegularMapULift.{u, v} k c (ULift.up (1 : D)) = ULift.up (algebraMap k D c) := by
  rw [scalarRegularMapULift_apply, mul_one]

@[simp]
theorem scalarResidueMapULift_apply (c a : k) :
    scalarResidueMapULift.{u, v} k c (ULift.up a) = ULift.up (c * a) := by
  change ULift.up (scalarResidueMap k c a) = ULift.up (c * a)
  rw [scalarResidueMap_apply]

/-- The scalar chain map transported by the universe-lift functor. -/
def scalarComplexMapULift (c : k) :
    (projectiveResolutionULift.{u, v} k).complex ⟶ (projectiveResolutionULift.{u, v} k).complex :=
  (F.mapHomologicalComplex (.down ℕ)).map (scalarComplexMap k c)

@[simp]
theorem scalarComplexMapULift_f (c : k) (n : ℕ) :
    (scalarComplexMapULift.{u, v} k c).f n = scalarRegularMapULift.{u, v} k c := rfl

@[simp]
theorem scalarComplexMapULift_one :
    scalarComplexMapULift.{u, v} k 1 = 𝟙 (projectiveResolutionULift.{u, v} k).complex := by
  change (F.mapHomologicalComplex (.down ℕ)).map (scalarComplexMap k 1) = 𝟙 _
  rw [scalarComplexMap_one, Functor.map_id]

theorem scalarComplexMapULift_mul (c d : k) :
    scalarComplexMapULift.{u, v} k (c * d) =
      scalarComplexMapULift.{u, v} k c ≫ scalarComplexMapULift.{u, v} k d := by
  change (F.mapHomologicalComplex (.down ℕ)).map (scalarComplexMap k (c * d)) =
    (F.mapHomologicalComplex (.down ℕ)).map (scalarComplexMap k c) ≫
      (F.mapHomologicalComplex (.down ℕ)).map (scalarComplexMap k d)
  rw [scalarComplexMap_mul, Functor.map_comp]

@[simp]
theorem scalarResidueMapULift_one : scalarResidueMapULift.{u, v} k 1 = 𝟙 (residueULift.{u, v} k) := by
  rw [scalarResidueMapULift, scalarResidueMap_one, F.map_id]

theorem scalarResidueMapULift_mul (c d : k) :
    scalarResidueMapULift.{u, v} k (c * d) =
      scalarResidueMapULift.{u, v} k c ≫ scalarResidueMapULift.{u, v} k d := by
  simp only [scalarResidueMapULift, scalarResidueMap_mul, F.map_comp]

/-- The lifted scalar chain map as a morphism of the lifted projective resolution. -/
def scalarResolutionHomULift (c : k) :
    ProjectiveResolution.Hom (projectiveResolutionULift.{u, v} k)
      (projectiveResolutionULift.{u, v} k) (scalarResidueMapULift.{u, v} k c) where
  hom := scalarComplexMapULift.{u, v} k c
  hom_f_zero_comp_π_f_zero := by
    rw [scalarComplexMapULift_f, projectiveResolutionULift_π_f_zero, ChainComplex.single₀_map_f_zero]
    change F.map (scalarRegularMap k c) ≫ F.map (quotientAugmentation k) =
      F.map (quotientAugmentation k) ≫ F.map (scalarResidueMap k c)
    rw [← F.map_comp, ← F.map_comp, scalarRegularMap_quotientAugmentation]

/-- The lifted scalar chain map commutes with the lifted quotient augmentation. -/
@[reassoc]
theorem scalarComplexMapULift_augmentation (c : k) :
    scalarComplexMapULift.{u, v} k c ≫ (projectiveResolutionULift.{u, v} k).π =
      (projectiveResolutionULift.{u, v} k).π ≫
        (ChainComplex.single₀ _).map (scalarResidueMapULift.{u, v} k c) :=
  (scalarResolutionHomULift.{u, v} k c).hom_comp_π

end ModuleCat.TrivSqZeroExtPeriodic
