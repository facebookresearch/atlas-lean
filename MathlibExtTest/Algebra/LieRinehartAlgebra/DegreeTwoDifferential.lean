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
