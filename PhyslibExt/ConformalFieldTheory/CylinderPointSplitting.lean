/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
/-
The formal Schwarzian definition and the unit-scale exponential calculation are adapted from
VOA/Modularity/Schwarzian.lean in Fedor-Popov/Lean_VOA,
commit b38cd3d8adb991088a070cd1621d0fb2a6f0eee3.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under the Apache License, Version 2.0.
Original author: Fedor K. Popov.
-/
module

public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Algebra.Rat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Point splitting for the free-boson current on a cylinder

## i. Overview

For the exponential coordinate with scale `a`, the pullback of the normalized plane-current
two-point kernel is `a² exp(a x) / (exp(a x) - 1)²`. Multiplication by `x²` removes its double
pole. The resulting formal power series has constant coefficient `1`, linear coefficient `0`,
and quadratic coefficient `-a²/12`. Consequently the finite part of half the current square,
the free-boson stress-tensor normalization, is `-a²/24`.

The plane-current normalization is `JJ ~ 1/x²`, obtained from the scalar convention in
Tong's (4.23) by `J = i sqrt(2/α') ∂X`. His (4.25) then reads `T = (1/2) :JJ:`.
The formal regular-part operation below implements subtraction of that plane double pole.

This is a formal short-distance calculation. The declarations concern the specified current
kernel and its coefficients; they do not construct a Hilbert-space field or prove a general
operator coordinate-transformation law.

## ii. Key results

- `cylinderCurrent_coeff_two`: the finite part of the cylinder-current two-point kernel.
- `freeBosonCylinderStress`: the point-split stress-tensor constant.
- `schwarzian_expMinusOne`: the corresponding unit-scale formal Schwarzian.
- `freeBosonCylinderStress_eq_schwarzian`: the point-split constant equals the `c = 1`
  Schwarzian correction at unit scale.

## iii. Table of contents

- A. The normalized cylinder-current kernel.
- B. Its short-distance coefficients and stress-tensor finite part.
- C. The formal Schwarzian calculation.

## iv. References

- [P. Di Francesco, P. Mathieu and D. Sénéchal, *Conformal Field Theory*][difrancesco1997cft].
- [Fedor K. Popov, *LeanVOA: Formal Schwarzian of the exponential coordinate*][popov2026schwarzian].
  Credit to the LeanVOA project of Fedor K. Popov and Leonardo Rastelli for the adapted calculation.
- [David Tong, *String Theory: Conformal Field Theory* (§4.4.1, (4.33), p. 85)][tong2009stringcft].
- [David Tong, *String Theory: Conformal Field Theory*
  (§4.3.1, (4.23), p. 78; §4.3.3, (4.25), p. 80)][tong2009stringcft].
-/

@[expose] public section

namespace ConformalFieldTheory

open PowerSeries

/-! ## A. The normalized cylinder-current kernel -/

/-- The entire formal series `(exp(x) - 1) / x`, with constant coefficient one. -/
noncomputable def reducedExp : PowerSeries ℂ :=
  mk fun n => algebraMap ℚ ℂ (1 / (n + 1).factorial)

/-- The exponential series at coordinate scale `a`. -/
noncomputable def scaledExp (a : ℂ) : PowerSeries ℂ := rescale a (exp ℂ)

/-- The double-pole-normalized cylinder current kernel:
`x² a² exp(a x) / (exp(a x) - 1)²`, with its regular extension to `a = 0`. -/
noncomputable def cylinderCurrent (a : ℂ) : PowerSeries ℂ :=
  scaledExp a * (rescale a reducedExp)⁻¹ ^ 2

lemma reducedExp_constantCoeff : constantCoeff reducedExp = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  norm_num [reducedExp, coeff_mk, Nat.factorial]

lemma reducedExp_coeff_one : coeff 1 reducedExp = (1 / 2 : ℂ) := by
  norm_num [reducedExp, coeff_mk, Nat.factorial]

lemma reducedExp_coeff_two : coeff 2 reducedExp = (1 / 6 : ℂ) := by
  norm_num [reducedExp, coeff_mk, Nat.factorial]

/-- Removing the constant coefficient of the exponential gives `x * reducedExp`. -/
lemma exp_sub_one_eq_X_mul_reducedExp :
    exp ℂ - 1 = X * reducedExp := by
  simpa [reducedExp, coeff_exp] using sub_const_eq_X_mul_shift (exp ℂ)

/-- The exponential coordinate difference has the factored denominator used by the kernel. -/
lemma scaledExp_sub_one (a : ℂ) :
    scaledExp a - 1 = C a * X * rescale a reducedExp := by
  have h := congrArg (rescale a) exp_sub_one_eq_X_mul_reducedExp
  simpa [scaledExp, map_sub, map_one, map_mul, rescale_X] using h

private lemma rescale_reducedExp_constantCoeff (a : ℂ) :
    constantCoeff (rescale a reducedExp) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simpa using reducedExp_constantCoeff

private lemma scaledExp_constantCoeff (a : ℂ) : constantCoeff (scaledExp a) = 1 := by
  unfold scaledExp
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale]
  simp

private lemma scaledExp_coeff_one (a : ℂ) : coeff 1 (scaledExp a) = a := by
  norm_num [scaledExp, coeff_rescale, coeff_exp, Nat.factorial]

private lemma rescale_reducedExp_inv_coeff_zero (a : ℂ) :
    coeff 0 (rescale a reducedExp)⁻¹ = 1 := by
  simp [coeff_inv, rescale_reducedExp_constantCoeff]

private lemma rescale_reducedExp_inv_coeff_one (a : ℂ) :
    coeff 1 (rescale a reducedExp)⁻¹ = -a / 2 := by
  have hdiag : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  rw [coeff_inv, hdiag]
  simp [rescale_reducedExp_constantCoeff, coeff_rescale, reducedExp_coeff_one,
    rescale_reducedExp_inv_coeff_zero]
  ring

private lemma rescale_reducedExp_inv_coeff_two (a : ℂ) :
    coeff 2 (rescale a reducedExp)⁻¹ = a ^ 2 / 12 := by
  have hdiag : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  rw [coeff_inv, hdiag]
  simp [rescale_reducedExp_constantCoeff, coeff_rescale, reducedExp_coeff_one,
    reducedExp_coeff_two, rescale_reducedExp_inv_coeff_zero,
    rescale_reducedExp_inv_coeff_one]
  ring

/-- Multiplying the normalized current kernel by its unit denominator recovers the numerator. -/
lemma cylinderCurrent_mul_denominator (a : ℂ) :
    cylinderCurrent a * (rescale a reducedExp) ^ 2 = scaledExp a := by
  have hu : (rescale a reducedExp)⁻¹ * rescale a reducedExp = 1 :=
    PowerSeries.inv_mul_cancel _ (by simp [rescale_reducedExp_constantCoeff])
  calc
    cylinderCurrent a * (rescale a reducedExp) ^ 2 =
        scaledExp a * ((rescale a reducedExp)⁻¹ * rescale a reducedExp) ^ 2 := by
      unfold cylinderCurrent
      ring
    _ = scaledExp a := by rw [hu, one_pow, mul_one]

/-! ## B. Short-distance coefficients -/

lemma cylinderCurrent_constantCoeff (a : ℂ) : constantCoeff (cylinderCurrent a) = 1 := by
  simp [cylinderCurrent, scaledExp_constantCoeff, rescale_reducedExp_constantCoeff]

lemma cylinderCurrent_coeff_one (a : ℂ) : coeff 1 (cylinderCurrent a) = 0 := by
  rw [cylinderCurrent, coeff_one_mul, coeff_one_pow]
  norm_num [scaledExp_coeff_one, rescale_reducedExp_constantCoeff,
    rescale_reducedExp_inv_coeff_one, scaledExp_constantCoeff]
  ring

/-- The regular term after subtracting the plane-current double pole is `-a²/12`. -/
theorem cylinderCurrent_coeff_two (a : ℂ) : coeff 2 (cylinderCurrent a) = -a ^ 2 / 12 := by
  have hdiag : Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} := rfl
  have hdiagOne : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  norm_num [cylinderCurrent, scaledExp, pow_two, coeff_mul, hdiag, hdiagOne,
    coeff_rescale, coeff_exp,
    rescale_reducedExp_inv_coeff_zero, rescale_reducedExp_inv_coeff_one,
    rescale_reducedExp_inv_coeff_two]
  ring

/-- The regular series left after subtracting the plane-current double pole. -/
noncomputable def currentRegularPart (a : ℂ) : PowerSeries ℂ :=
  mk fun n => coeff (n + 2) (cylinderCurrent a)

/-- The normalized current kernel has exactly the prescribed double pole and no simple pole. -/
lemma cylinderCurrent_eq (a : ℂ) :
    cylinderCurrent a = 1 + X ^ 2 * currentRegularPart a := by
  ext n
  cases n with
  | zero =>
    simpa [coeff_X_pow_mul'] using cylinderCurrent_constantCoeff a
  | succ n =>
    cases n with
    | zero => simp [coeff_X_pow_mul', cylinderCurrent_coeff_one]
    | succ n => simp [coeff_X_pow_mul', currentRegularPart, coeff_mk]

lemma currentRegularPart_constantCoeff (a : ℂ) :
    constantCoeff (currentRegularPart a) = -a ^ 2 / 12 := by
  rw [← coeff_zero_eq_constantCoeff_apply, currentRegularPart, coeff_mk]
  exact cylinderCurrent_coeff_two a

/-- With `T = (1/2) :JJ:`, the point-split cylinder stress has finite part `-a²/24`.
For the spatial-cylinder convention `z = exp(-i w)`, `a = -i` gives `+1/24`.

Source: [David Tong, *String Theory: Conformal Field Theory*
(§4.4.1, (4.33), p. 85)][tong2009stringcft]. -/
theorem freeBosonCylinderStress (a : ℂ) :
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart a) =
    -a ^ 2 / 24 := by
  rw [currentRegularPart_constantCoeff]
  ring

/-! ## C. The formal Schwarzian calculation -/

/-- The totalized formal Schwarzian. Its coordinate interpretation requires that the derivative
have nonzero constant coefficient. -/
noncomputable def schwarzian (f : PowerSeries ℂ) : PowerSeries ℂ :=
  derivative (derivative (derivative f)) * (derivative f)⁻¹ -
    (3 / 2 : ℂ) • (derivative (derivative f) * (derivative f)⁻¹) ^ 2

/-- The unit-scale exponential coordinate `exp(x) - 1`. -/
noncomputable def expMinusOne : PowerSeries ℂ := exp ℂ - 1

lemma derivative_expMinusOne : derivative expMinusOne = exp ℂ := by
  simp [expMinusOne, derivative_exp]

/-- The unit-scale exponential coordinate has Schwarzian `-1/2`.

Adapted from `VOA.schwarzian_expMinusOne` by Fedor K. Popov in Lean_VOA; the derivative API
is updated to the pinned Mathlib derivation. Credit also to the Lean_VOA project of Fedor Popov
and Leonardo Rastelli.

Source: [Fedor K. Popov, *LeanVOA: Formal Schwarzian of the exponential coordinate*
(`VOA.schwarzian_expMinusOne`)][popov2026schwarzian]. -/
theorem schwarzian_expMinusOne : schwarzian expMinusOne =
    (-(1 / 2) : ℂ) • (1 : PowerSeries ℂ) := by
  have hd1 := derivative_expMinusOne
  have hd2 : derivative (derivative expMinusOne) = exp ℂ := by
    rw [hd1, derivative_exp]
  have hd3 : derivative (derivative (derivative expMinusOne)) = exp ℂ := by
    rw [hd2, derivative_exp]
  have hinv : exp ℂ * (exp ℂ)⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp)
  rw [schwarzian, hd3, hd2, hd1, hinv, one_pow]
  calc
    (1 : PowerSeries ℂ) - (3 / 2 : ℂ) • 1 = ((1 : ℂ) - 3 / 2) • 1 := by
      rw [sub_smul, one_smul]
    _ = (-(1 / 2) : ℂ) • 1 := by norm_num

/-- At unit scale, the point-split free-boson constant is precisely the Schwarzian correction
with coefficient `c/12 = 1/12`.

Source: [David Tong, *String Theory: Conformal Field Theory*
(§4.4, (4.31), p. 84)][tong2009stringcft]. -/
theorem freeBosonCylinderStress_eq_schwarzian :
    (1 / 2 : ℂ) * constantCoeff (currentRegularPart 1) =
      (1 / 12 : ℂ) * constantCoeff (schwarzian expMinusOne) := by
  rw [freeBosonCylinderStress, schwarzian_expMinusOne]
  norm_num

end ConformalFieldTheory
