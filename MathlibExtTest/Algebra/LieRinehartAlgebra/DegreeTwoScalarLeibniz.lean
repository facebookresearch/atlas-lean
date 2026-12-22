/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.LieRinehartAlgebra.DegreeTwoScalarLeibniz
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! The two contributions to the scalar product rule on polynomial forms. -/

open LieRinehartCohomology MvPolynomial
open scoped LieRing

noncomputable section

private abbrev P := MvPolynomial (Fin 3) ℚ
private abbrev Der := Derivation ℚ P P
private abbrev Y : P := X 1
private def dx : Der := pderiv 0
private def dy : Der := pderiv 1
private def dz : Der := pderiv 2

private def coord (i : Fin 3) : OneCochain P Der where
  toFun v := v (X i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] private lemma coord_apply (i : Fin 3) (v : Der) : coord i v = v (X i) := rfl

private lemma partials_commute (i j : Fin 3) :
    ⁅pderiv (R := ℚ) i, pderiv j⁆ = (0 : Der) := by
  apply Derivation.ext
  intro p
  change pderiv i (pderiv j p) - pderiv j (pderiv i p) = 0
  exact sub_eq_zero.mpr (pderiv_comm i j p)

private abbrev orientation : TwoCochain P Der := wedge₁₁ (coord 0) (coord 2)
private abbrev ω : TwoCochain P Der := Y • orientation

private lemma d_weighted (g : P) : d₂₃ ℚ (g • orientation) ![dx, dy, dz] = -dy g := by
  rw [d₂₃_apply, show ⁅dx, dy⁆ = 0 from partials_commute 0 1,
    show ⁅dx, dz⁆ = 0 from partials_commute 0 2,
    show ⁅dy, dz⁆ = 0 from partials_commute 1 2]
  simp [smul_apply, dx, dy, dz]

private lemma wedge_value : wedge₁₂ (d₀₁ ℚ (Y ^ 2)) ω ![dx, dy, dz] = -(2 * Y ^ 2) := by
  rw [wedge₁₂_apply]
  simp [smul_apply, dx, dy, dz, pow_two]
  ring

private lemma scaled_value : ((Y ^ 2) • d₂₃ ℚ ω) ![dx, dy, dz] = -(Y ^ 2) := by
  rw [smul_apply, d_weighted]
  simp [dy]

-- The left side is evaluated directly, independently of the product-rule proof.
private lemma total_value : d₂₃ ℚ ((Y ^ 2) • ω) ![dx, dy, dz] = -(3 * Y ^ 2) := by
  rw [smul_smul]
  change d₂₃ ℚ ((Y ^ 2 * Y) • orientation) ![dx, dy, dz] = _
  rw [d_weighted, ← pow_succ]
  simp [dy]

example : d₂₃ ℚ ((Y ^ 2) • ω) ![dx, dy, dz] =
    (wedge₁₂ (d₀₁ ℚ (Y ^ 2)) ω + (Y ^ 2) • d₂₃ ℚ ω) ![dx, dy, dz] := by
  rw [d₂₃_smul]

-- Evaluation at Y = 1 reads the two distinct nonzero terms and the actual total.
example :
    let atOne := eval (fun _ : Fin 3 ↦ (1 : ℚ))
    atOne (wedge₁₂ (d₀₁ ℚ (Y ^ 2)) ω ![dx, dy, dz]) = -2 ∧
      atOne (((Y ^ 2) • d₂₃ ℚ ω) ![dx, dy, dz]) = -1 ∧
      atOne (d₂₃ ℚ ((Y ^ 2) • ω) ![dx, dy, dz]) = -3 := by
  dsimp only
  rw [wedge_value, scaled_value, total_value]
  norm_num

private abbrev scaledZ : Der := Y • dz

-- Scaling the third direction makes the bracket term nonzero in the same example.
example : d₂₃ ℚ ((Y ^ 2) • ω) ![dx, dy, scaledZ] = -(3 * Y ^ 3) := by
  have hx : ⁅dx, scaledZ⁆ = 0 := by
    change ⁅dx, Y • dz⁆ = 0
    rw [LieRinehartRing.leibniz_smul_right dx dz Y,
      show ⁅dx, dz⁆ = 0 from partials_commute 0 2,
      show ⁅dx, Y⁆ = (0 : P) from pderiv_X_of_ne (by decide), smul_zero, zero_smul, zero_add]
  have hy : ⁅dy, scaledZ⁆ = dz := by
    change ⁅dy, Y • dz⁆ = dz
    rw [LieRinehartRing.leibniz_smul_right dy dz Y,
      show ⁅dy, dz⁆ = 0 from partials_commute 1 2,
      show ⁅dy, Y⁆ = (1 : P) from pderiv_X_self 1, smul_zero, one_smul, zero_add]
  rw [d₂₃_apply, show ⁅dx, dy⁆ = 0 from partials_commute 0 1, hx, hy]
  have anchorValue : ((Y ^ 2) • ω) ![dx, scaledZ] = Y ^ 4 := by
    simp [smul_apply, dx, dz, pow_succ, mul_assoc]
  have bracketValue : ((Y ^ 2) • ω) ![dz, dx] = -(Y ^ 3) := by
    simp [smul_apply, dx, dz, pow_succ]
  have zero₁ : ((Y ^ 2) • ω) ![dy, scaledZ] = 0 := by simp [smul_apply, dy, dz]
  have zero₂ : ((Y ^ 2) • ω) ![dx, dy] = 0 := by simp [smul_apply, dx, dy]
  have zero₃ : ((Y ^ 2) • ω) ![0, scaledZ] = 0 := by simp [smul_apply]
  have zero₄ : ((Y ^ 2) • ω) ![0, dy] = 0 := by simp [smul_apply]
  rw [anchorValue, bracketValue, zero₁, zero₂, zero₃, zero₄]
  simp only [lie_zero, zero_sub, add_zero, sub_zero]
  change -pderiv 1 (Y ^ 4) - -(Y ^ 3) = _
  have h : pderiv 1 (Y ^ 4) = 4 * Y ^ 3 := by simp
  rw [h]
  ring
