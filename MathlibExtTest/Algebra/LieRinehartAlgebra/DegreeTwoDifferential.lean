/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.DegreeTwoDifferential
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The degree-two coboundary on polynomial differential forms in three coordinates. -/

open LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev Der := Derivation ℚ P P

private def dx : Der := pderiv 0
private def dy : Der := pderiv 1
private def dz : Der := pderiv 2

private def coord (i : Fin 3) : OneCochain P Der where
  toFun D := D (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coord_apply (i : Fin 3) (D : Der) : coord i D = D (X i) := rfl

private lemma partials_commute (i j : Fin 3) :
    ⁅pderiv (R := ℚ) i, pderiv j⁆ = (0 : Der) := by
  apply Derivation.ext
  intro p
  change pderiv i (pderiv j p) - pderiv j (pderiv i p) = 0
  exact sub_eq_zero.mpr (pderiv_comm i j p)

-- The middle anchor term of d(Y dX ∧ dZ) has a negative sign on (∂X, ∂Y, ∂Z).
example : d₂₃ ℚ ((X 1 : P) • wedge₁₁ (coord 0) (coord 2)) ![dx, dy, dz] = -1 := by
  rw [d₂₃_apply]
  have commXY : ⁅dx, dy⁆ = 0 := partials_commute 0 1
  have commXZ : ⁅dx, dz⁆ = 0 := partials_commute 0 2
  have commYZ : ⁅dy, dz⁆ = 0 := partials_commute 1 2
  rw [commXY, commXZ, commYZ]
  simp [smul_apply, dx, dy, dz]

private abbrev weighted : OneCochain P Der := (X 0 : P) • coord 1

-- The first coboundary in the composite need not vanish.
example : d₁₂ ℚ weighted ![dx, dy] = 1 := by
  rw [d₁₂_apply, show ⁅dx, dy⁆ = 0 from partials_commute 0 1]
  simp [weighted, dx, dy]

example : d₂₃ ℚ (d₁₂ ℚ weighted) ![dx, dy, dz] = 0 := by
  have h := DFunLike.congr_fun (d₂₃_comp_d₁₂ ℚ (A := P) (L := Der)) weighted
  change d₂₃ ℚ (d₁₂ ℚ weighted) = 0 at h
  rw [h, zero_apply]

private abbrev Y : P := X 1
private abbrev scaledZ : Der := Y • dz
private abbrev squaredForm : TwoCochain P Der := Y ^ 2 • wedge₁₁ (coord 0) (coord 2)

private lemma bracket_y_scaledZ : ⁅dy, scaledZ⁆ = dz := by
  change ⁅dy, Y • dz⁆ = dz
  rw [LieRinehartRing.leibniz_smul_right dy dz Y, show ⁅dy, dz⁆ = 0 from partials_commute 1 2]
  have h : ⁅dy, Y⁆ = (1 : P) := pderiv_X_self 1
  rw [h, smul_zero, one_smul, zero_add]

private lemma bracket_x_scaledZ : ⁅dx, scaledZ⁆ = 0 := by
  change ⁅dx, Y • dz⁆ = 0
  rw [LieRinehartRing.leibniz_smul_right dx dz Y, show ⁅dx, dz⁆ = 0 from partials_commute 0 2]
  have h : ⁅dx, Y⁆ = (0 : P) := pderiv_X_of_ne (by decide)
  rw [h, smul_zero, zero_smul, zero_add]

-- The last bracket is nonzero: it differentiates Z to one.
example : ⁅dy, scaledZ⁆ (X 2) = (1 : P) := by
  rw [bracket_y_scaledZ]
  exact pderiv_X_self 2

private lemma middle_anchor : -⁅dy, squaredForm ![dx, scaledZ]⁆ = -(3 * Y ^ 2) := by
  have h : squaredForm ![dx, scaledZ] = Y ^ 3 := by
    simp [smul_apply, dx, dz, pow_succ]
  rw [h]
  change -pderiv 1 (Y ^ 3) = -(3 * Y ^ 2)
  simp

private lemma last_bracket : -squaredForm ![⁅dy, scaledZ⁆, dx] = Y ^ 2 := by
  rw [bracket_y_scaledZ]
  simp [smul_apply, dx, dz]

private lemma scaled_value : d₂₃ ℚ squaredForm ![dx, dy, scaledZ] = -(2 * Y ^ 2) := by
  rw [d₂₃_apply, show ⁅dx, dy⁆ = 0 from partials_commute 0 1, bracket_x_scaledZ]
  have h₁ : squaredForm ![dy, scaledZ] = 0 := by
    simp [smul_apply, dy, dz]
  have h₂ : squaredForm ![dx, dy] = 0 := by
    simp [smul_apply, dx, dy]
  have h₃ : squaredForm ![0, scaledZ] = 0 := by simp [smul_apply]
  have h₄ : squaredForm ![0, dy] = 0 := by simp [smul_apply]
  rw [h₁, h₂, h₃, h₄]
  simp only [lie_zero, sub_zero, add_zero, zero_sub]
  rw [sub_eq_add_neg, middle_anchor, last_bracket]
  ring

-- Sending Y to 1 distinguishes the actual value from omitting or reversing the bracket term.
example : (eval (fun _ : Fin 3 ↦ (1 : ℚ))) (d₂₃ ℚ squaredForm ![dx, dy, scaledZ]) = -2 := by
  rw [scaled_value]
  norm_num

example : d₂₃ ℚ squaredForm ![dx, dy, scaledZ] ≠ -(3 * Y ^ 2) ∧
    d₂₃ ℚ squaredForm ![dx, dy, scaledZ] ≠ -(4 * Y ^ 2) := by
  rw [scaled_value]
  constructor <;> intro h
  all_goals
    have he := congrArg (eval (fun _ : Fin 3 ↦ (1 : ℚ))) h
    norm_num at he
