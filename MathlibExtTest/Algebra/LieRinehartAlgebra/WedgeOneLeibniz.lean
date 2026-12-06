/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.WedgeOneLeibniz
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The signed terms of the wedge Leibniz rule on polynomial coordinate derivations. -/

open LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev Der := Derivation ℚ P P
private abbrev Y : P := X 1
private abbrev Z : P := X 2
private def dx : Der := pderiv 0
private def dy : Der := pderiv 1
private def dz : Der := pderiv 2

private def coordinate (i : Fin 3) : OneCochain P Der where
  toFun v := v (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coordinate_apply (i : Fin 3) (v : Der) : coordinate i v = v (X i) := rfl

private lemma partials_commute (i j : Fin 3) :
    ⁅pderiv (R := ℚ) i, pderiv j⁆ = (0 : Der) := by
  apply Derivation.ext
  intro p
  change pderiv i (pderiv j p) - pderiv j (pderiv i p) = 0
  exact sub_eq_zero.mpr (pderiv_comm i j p)

private lemma bracket_xy : ⁅dx, dy⁆ = 0 := partials_commute 0 1
private lemma bracket_xz : ⁅dx, dz⁆ = 0 := partials_commute 0 2
private lemma bracket_yz : ⁅dy, dz⁆ = 0 := partials_commute 1 2

private abbrev α : OneCochain P Der := Y • coordinate 0
private abbrev β : OneCochain P Der := (Y + Z) • coordinate 2

private lemma first_term : wedge₂₁ (d₁₂ ℚ α) β ![dx, dy, dz] = -(Y + Z) := by
  simp only [wedge₂₁_apply, d₁₂_apply, bracket_xy, bracket_xz, bracket_yz]
  simp [dx, dy, dz]

private lemma second_term : wedge₁₂ α (d₁₂ ℚ β) ![dx, dy, dz] = Y := by
  simp only [wedge₁₂_apply, d₁₂_apply, bracket_xy, bracket_xz, bracket_yz]
  simp [dx, dy, dz]

-- Evaluate the left side directly, by the six terms of the degree-two coboundary.
private lemma total : d₂₃ ℚ (wedge₁₁ α β) ![dx, dy, dz] = -(2 * Y + Z) := by
  rw [d₂₃_apply, bracket_xy, bracket_xz, bracket_yz]
  simp [dx, dy, dz]
  ring

example : d₂₃ ℚ (wedge₁₁ α β) ![dx, dy, dz] =
    (wedge₂₁ (d₁₂ ℚ α) β - wedge₁₂ α (d₁₂ ℚ β)) ![dx, dy, dz] := by
  rw [d₂₃_wedge₁₁]

-- At Y = 1 and Z = 2 both terms survive and subtract to the direct evaluation.
example :
    let atPoint := eval (![0, 1, 2] : Fin 3 → ℚ)
    atPoint (wedge₂₁ (d₁₂ ℚ α) β ![dx, dy, dz]) = -3 ∧
      atPoint (wedge₁₂ α (d₁₂ ℚ β) ![dx, dy, dz]) = 1 ∧
      atPoint (d₂₃ ℚ (wedge₁₁ α β) ![dx, dy, dz]) = -4 := by
  dsimp only
  rw [first_term, second_term, total]
  norm_num
