/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.CochainPullback
import Mathlib.Algebra.LieRinehartAlgebra.Subalgebra
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Restriction of polynomial cochains to derivations that fix one coordinate. -/

open LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev Der := Derivation ℚ P P

private def dx : Der := pderiv 0
private def dy : Der := pderiv 1
private def dz : Der := pderiv 2

private def tangentToSlices : LieRinehartSubalgebra P Der where
  carrier := {D | D (X 2) = 0}
  zero_mem' := rfl
  add_mem' := by intro D E hD hE; change D (X 2) + E (X 2) = 0; rw [hD, hE, add_zero]
  smul_mem' := by intro a D hD; change a * D (X 2) = 0; rw [hD, mul_zero]
  lie_mem' := by
    intro D E hD hE
    change D (E (X 2)) - E (D (X 2)) = 0
    rw [hD, hE, map_zero, map_zero, sub_zero]

private abbrev inclusion := tangentToSlices.incl ℚ

private def tx : tangentToSlices := ⟨dx, pderiv_X_of_ne (by decide)⟩
private def ty : tangentToSlices := ⟨dy, pderiv_X_of_ne (by decide)⟩

-- The inclusion carries the nonzero derivation ∂X but misses ∂Z.
example : inclusion tx (X 0) = (1 : P) := by
  change dx (X 0) = 1
  simp [dx]

example : ¬ Function.Surjective inclusion := by
  intro surj
  obtain ⟨x, hx⟩ := surj dz
  have h : dz (X 2) = 0 := by
    rw [← hx]
    exact x.property
  simp [dz] at h

private def coordinateForm (i : Fin 3) : OneCochain P Der where
  toFun D := D (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coordinateForm_apply (i : Fin 3) (D : Der) :
    coordinateForm i D = D (X i) := rfl

-- A nonzero ambient coboundary disappears, while the anchor in the X direction survives.
example : d₀₁ ℚ (L := Der) (X 2 : P) dz = 1 := by simp [dz]

example : inclusion.pullbackOne (d₀₁ ℚ (X 2 : P)) = 0 := by
  rw [inclusion.pullbackOne_d₀₁]
  apply LinearMap.ext
  intro x
  rw [d₀₁_apply, LinearMap.zero_apply]
  exact x.property

example : inclusion.pullbackOne (d₀₁ ℚ (X 0 : P)) tx = 1 := by
  simp only [LieRinehartAlgebra.Hom.pullbackOne_apply, d₀₁_apply]
  change dx (X 0) = 1
  simp [dx]

private def weightedDY : OneCochain P Der := (X 0 : P) • coordinateForm 1

private lemma commute_dx_dy : ⁅dx, dy⁆ = 0 := by
  apply Derivation.ext
  intro f
  change pderiv (R := ℚ) (0 : Fin 3) (pderiv 1 f) - pderiv 1 (pderiv 0 f) = 0
  exact sub_eq_zero.mpr (pderiv_comm 0 1 f)

example : d₁₂ ℚ (inclusion.pullbackOne weightedDY) ![tx, ty] = 1 := by
  rw [← inclusion.pullbackTwo_d₁₂, LieRinehartAlgebra.Hom.pullbackTwo_apply]
  change d₁₂ ℚ weightedDY ![dx, dy] = 1
  rw [d₁₂_apply, commute_dx_dy]
  simp [weightedDY, dx, dy]

example : wedge₁₁ (inclusion.pullbackOne (coordinateForm 0))
    (inclusion.pullbackOne (coordinateForm 1)) ![tx, ty] = 1 := by
  rw [← inclusion.pullbackTwo_wedge₁₁, LieRinehartAlgebra.Hom.pullbackTwo_apply]
  change wedge₁₁ (coordinateForm 0) (coordinateForm 1) ![dx, dy] = 1
  simp [dx, dy]

example : (inclusion.comp LieRinehartAlgebra.Hom.id).pullbackOne weightedDY =
    inclusion.pullbackOne weightedDY := by
  rw [LieRinehartAlgebra.Hom.pullbackOne_comp, LieRinehartAlgebra.Hom.pullbackOne_id,
    LinearMap.comp_id]
