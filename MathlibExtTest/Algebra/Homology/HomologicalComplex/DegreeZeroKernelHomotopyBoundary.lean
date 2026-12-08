/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Prod
import MathlibExt.Algebra.Homology.HomologicalComplex.DegreeZeroKernel

/-! # A split closed inclusion need not be the degree-zero kernel

The differential on `ℤ³` projects to the third coordinate in degree zero and vanishes
thereafter. Projection onto just the first coordinate is a chain projector, but its split
inclusion misses the closed second coordinate. The identity is homotopic to projection
onto both closed coordinates, not to the smaller projector.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace DegreeZeroKernelHomotopyBoundaryTest

private abbrev Scalar := ModuleCat.of ℤ ℤ
private abbrev Plane := ModuleCat.of ℤ (ℤ × ℤ)
private abbrev Ambient := ModuleCat.of ℤ ((ℤ × ℤ) × ℤ)

private def planeIn : Plane ⟶ Ambient := ModuleCat.ofHom (LinearMap.inl ℤ _ _)
private def planeOut : Ambient ⟶ Plane := ModuleCat.ofHom (LinearMap.fst ℤ _ _)
private def lineIn : Scalar ⟶ Ambient := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ) ≫ planeIn
private def lineOut : Ambient ⟶ Scalar := planeOut ≫ ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
private def lastCoordinate : Ambient ⟶ Ambient :=
  ModuleCat.ofHom ((LinearMap.inr ℤ _ _).comp (LinearMap.snd ℤ _ _))

private def differentials (n : ℕ) : Ambient ⟶ Ambient := if n = 0 then lastCoordinate else 0

private theorem differentials_sq (n : ℕ) : differentials n ≫ differentials (n + 1) = 0 := by
  simp [differentials]

private abbrev A : CochainComplex (ModuleCat ℤ) ℕ :=
  CochainComplex.of (fun _ ↦ Ambient) differentials differentials_sq

private theorem degreeZero_d : A.d 0 1 = lastCoordinate :=
  CochainComplex.of_d (fun _ ↦ Ambient) differentials 0

private def narrow : A ⟶ A where
  f _ := lineOut ≫ lineIn
  comm' i j hij := by
    have hj : i + 1 = j := hij
    subst j
    have hd : A.d i (i + 1) = differentials i :=
      CochainComplex.of_d (fun _ ↦ Ambient) differentials i
    rw [hd]
    by_cases hi : i = 0
    · rw [differentials, ite_eq_left hi]
      rfl
    · simp [differentials, hi]

private theorem line_closed : lineIn ≫ A.d 0 1 = 0 := by rw [degreeZero_d]; rfl

/-- This inclusion is split and closed, and its projector is literally the degree-zero
component of an idempotent cochain map. The first differential is nonzero. -/
example : lineIn ≫ lineOut = 𝟙 Scalar ∧ lineOut ≫ lineIn = narrow.f 0 ∧
    lineIn ≫ A.d 0 1 = 0 ∧ narrow ≫ narrow = narrow ∧ A.d 0 1 ((2, 3), 7) = ((0, 0), 7) := by
  refine ⟨rfl, rfl, line_closed, ?_, ?_⟩
  · apply HomologicalComplex.hom_ext
    intro n
    rfl
  · rw [degreeZero_d]
    rfl

private def retained : Scalar ⟶ Ambient :=
  ModuleCat.ofHom (3 • LinearMap.inl ℤ ℤ ℤ) ≫ planeIn

private def missed : Scalar ⟶ Ambient :=
  ModuleCat.ofHom (5 • LinearMap.inr ℤ ℤ ℤ) ≫ planeIn

private theorem retained_closed : retained ≫ A.d 0 1 = 0 := by rw [degreeZero_d]; rfl
private theorem missed_closed : missed ≫ A.d 0 1 = 0 := by rw [degreeZero_d]; rfl

/-- The proposed lift through the smaller retraction retains the first arrow but loses
an independent closed arrow in the second coordinate. -/
example : (retained ≫ lineOut ≫ lineIn) 1 = retained 1 ∧ retained 1 = ((3, 0), 0) ∧
    (missed ≫ lineOut ≫ lineIn) 1 = ((0, 0), 0) ∧ missed 1 = ((0, 5), 0) ∧
    retained ≫ A.d 0 1 = 0 ∧ missed ≫ A.d 0 1 = 0 :=
  ⟨rfl, rfl, rfl, rfl, retained_closed, missed_closed⟩

/-- No limit structure exists on this exact smaller fork: the second coordinate of
any arrow through its inclusion is zero, regardless of the proposed lift. -/
example : ¬ Nonempty (IsLimit (KernelFork.ofι lineIn line_closed)) := by
  rintro ⟨limit⟩
  let lifted := KernelFork.IsLimit.lift' limit missed missed_closed
  have h := congrArg (fun f : Scalar ⟶ Ambient ↦ (f 1).1.2) lifted.property
  change (0 : ℤ) = 5 at h
  exact (by decide : (0 : ℤ) ≠ 5) h

private theorem no_incoming (s : ∀ i j, A.X i ⟶ A.X j) : prevD 0 s = 0 := by
  rw [prevD_nat]
  change s 0 0 ≫ A.d 0 0 = 0
  rw [A.shape 0 0 (by decide), comp_zero]

/-- The missing cycle also obstructs a homotopy directly in degree zero. -/
example : ¬ Nonempty (Homotopy (𝟙 A) narrow) := by
  rintro ⟨h⟩
  have eq := h.comm 0
  rw [id_f, dNext_eq h.hom (show (ComplexShape.up ℕ).Rel 0 1 by decide),
    no_incoming, add_zero, degreeZero_d] at eq
  have hz : (lastCoordinate ≫ h.hom 1 0) ((0, 5), 0) = 0 := by
    change h.hom 1 0 (lastCoordinate ((0, 5), 0)) = 0
    rw [show lastCoordinate ((0, 5), 0) = 0 from rfl, map_zero]
  have read := congrArg (fun f : Ambient ⟶ Ambient ↦ (f ((0, 5), 0)).1.2) eq
  change (5 : ℤ) = ((lastCoordinate ≫ h.hom 1 0) ((0, 5), 0)).1.2 + 0 at read
  rw [hz, add_zero] at read
  exact (by decide : (5 : ℤ) ≠ 0) read

private def contraction (i j : ℕ) : A.X i ⟶ A.X j :=
  if i = 1 ∧ j = 0 then 𝟙 Ambient else 0

private theorem contraction_zero (i j : ℕ) (h : ¬ (ComplexShape.up ℕ).Rel j i) :
    contraction i j = 0 := by
  have h' : ¬ (i = 1 ∧ j = 0) := by
    rintro ⟨rfl, rfl⟩
    exact h (by decide)
  simp [contraction, h']

private def wide : A ⟶ A := 𝟙 A - Homotopy.nullHomotopicMap contraction

private def wideHomotopy : Homotopy (𝟙 A) wide :=
  Homotopy.equivSubZero.symm (by
    change Homotopy (𝟙 A - (𝟙 A - Homotopy.nullHomotopicMap contraction)) 0
    rw [sub_sub_cancel]
    exact Homotopy.nullHomotopy contraction contraction_zero)

private theorem wide_projector : planeOut ≫ planeIn = wide.f 0 := by
  change planeOut ≫ planeIn = (𝟙 A - Homotopy.nullHomotopicMap contraction).f 0
  rw [sub_f_apply, id_f]
  change planeOut ≫ planeIn = 𝟙 Ambient - (dNext 0 contraction + prevD 0 contraction)
  rw [dNext_eq contraction (show (ComplexShape.up ℕ).Rel 0 1 by decide), no_incoming,
    add_zero, degreeZero_d]
  simp only [contraction, and_self, ite_eq_left, Category.comp_id]
  apply ConcreteCategory.hom_ext
  intro x
  change (x.1, 0) = ((x.1.1 - 0, x.1.2 - 0), x.2 - x.2)
  simp

private theorem plane_closed : planeIn ≫ A.d 0 1 = 0 := by rw [degreeZero_d]; rfl

private def actualKernel :=
  kernelIsLimitOfDegreeZeroHomotopy wideHomotopy planeIn planeOut rfl wide_projector plane_closed

private def actualLift : Scalar ⟶ Plane := actualKernel.lift (KernelFork.ofι missed missed_closed)

/-- With a homotopy to the wider projector, the original kernel lift reads the missing
coordinate and its inclusion recovers the independently supplied closed arrow. -/
example : actualLift 1 = (0, 5) ∧ (actualLift ≫ planeIn) 1 = missed 1 := ⟨rfl, rfl⟩

end DegreeZeroKernelHomotopyBoundaryTest
