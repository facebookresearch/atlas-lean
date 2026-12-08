/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.WeilSpectrum
import Mathlib.Algebra.Field.Rat

/-!
The identity and the endomorphism killing the infinitesimal coefficient of the
rational dual numbers differ on the original infinitesimal generator. Their relative
spectrum maps over the rational field agree at every stage: each coordinate of a
square-zero point is zero in the field.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj

namespace WeilSpectrumFieldNonfaithfulnessTest

open WeilSpectrum
attribute [local instance] PointwiseRingTest.typeCommRingObj

private abbrev W := DualNumber ℚ
private abbrev D := firstOrderInfinitesimals (C := Type) ℚ
private abbrev coord := firstOrderInfinitesimals.ι (C := Type) ℚ

private def scalars : ℚ →+* (𝟙_ (Type 0) ⟶ ℚ) where
  toFun a := ↾fun _ ↦ a
  map_zero' := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_one' := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_add' _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl
  map_mul' _ _ := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl

private abbrev rep := dualNumberRepresentableBy scalars
private abbrev keep : W →ₐ[ℚ] W := AlgHom.id ℚ W
private def kill : W →ₐ[ℚ] W := TrivSqZeroExt.map (0 : ℚ →ₗ[ℚ] ℚ)
private abbrev keepDisk : D ⟶ D := WeilSpectrum.map rep rep keep
private abbrev killDisk : D ⟶ D := WeilSpectrum.map rep rep kill

private def probe : W := TrivSqZeroExt.inr (1 : ℚ)

private theorem kill_probe : kill probe = 0 := by
  simp only [kill, probe, TrivSqZeroExt.map_inr, LinearMap.zero_apply, TrivSqZeroExt.inr_zero]

example : TrivSqZeroExt.snd (keep probe) = (1 : ℚ) ∧
    TrivSqZeroExt.snd (kill probe) = (0 : ℚ) := ⟨rfl, by rw [kill_probe, TrivSqZeroExt.snd_zero]⟩

private theorem different : keep ≠ kill := by
  intro h
  have e := congrArg (fun f : W →ₐ[ℚ] W ↦ TrivSqZeroExt.snd (f probe)) h
  change (1 : ℚ) = TrivSqZeroExt.snd (kill probe) at e
  rw [kill_probe, TrivSqZeroExt.snd_zero] at e
  exact one_ne_zero e

private theorem originalCoordZero {T : Type} (x : T ⟶ D) (t : T) : (x ≫ coord) t = 0 := by
  have h := ConcreteCategory.congr_hom (firstOrderInfinitesimals.comp_ι_mul_comp_ι ℚ x) t
  change (x ≫ coord) t * (x ≫ coord) t = (0 : ℚ) at h
  exact mul_self_eq_zero.mp h

private theorem keepRead {T : Type} (x : T ⟶ D) (t : T) : (x ≫ keepDisk ≫ coord) t = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars T
  have h : (x ≫ keepDisk) ≫ coord = x ≫ coord := by
    rw [← dualNumber_homEquiv_eps scalars, homEquiv_comp_map]
    exact dualNumber_homEquiv_eps scalars x
  exact (ConcreteCategory.congr_hom ((Category.assoc x keepDisk coord).symm.trans h) t).trans
    (originalCoordZero x t)

private theorem killRead {T : Type} (x : T ⟶ D) (t : T) : (x ≫ killDisk ≫ coord) t = 0 := by
  let := PolynomialLocus.scalarAlgebra ℚ scalars T
  have h : (x ≫ killDisk) ≫ coord = 0 := by
    rw [← dualNumber_homEquiv_eps scalars, homEquiv_comp_map]
    change (rep.homEquiv x : PointHom scalars W T) (kill probe) = 0
    rw [kill_probe, map_zero]
  exact ConcreteCategory.congr_hom ((Category.assoc x killDisk coord).symm.trans h) t

private theorem equalAtStage (T : Type) (x : T ⟶ D) : x ≫ keepDisk = x ≫ killDisk := by
  apply firstOrderInfinitesimals.hom_ext
  apply ConcreteCategory.hom_ext
  intro t
  exact (ConcreteCategory.congr_hom (Category.assoc x keepDisk coord) t).trans
    ((keepRead x t).trans ((killRead x t).symm.trans
      (ConcreteCategory.congr_hom (Category.assoc x killDisk coord) t).symm))

example : keep ≠ kill ∧ ∀ (T : Type) (x : T ⟶ D), x ≫ keepDisk = x ≫ killDisk :=
  ⟨different, equalAtStage⟩

example : keepDisk = killDisk := by
  simpa only [Category.id_comp] using equalAtStage D (𝟙 D)

end WeilSpectrumFieldNonfaithfulnessTest
