/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.Astrophysics.ChandrasekharMass
import PhyslibExt.Astrophysics.ChandrasekharMass.ElectronGas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open PhyslibExt.Astrophysics.WhiteDwarf Real Set

-- A constant profile is not a star, but its integral must be the volume times its density.
example {a ρc b : ℝ} (ha : 0 < a) :
    enclosedMass (fun _ => 1) a ρc b = (4 / 3 : ℝ) * π * (a * b) ^ 3 * ρc := by
  rw [enclosedMass_eq_dimensionless _ ha]
  simp only [one_pow, mul_one, integral_pow, Nat.reduceAdd, zero_pow, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, sub_zero, Nat.cast_ofNat]
  ring

-- Zero enclosed radius gives no mass, whatever the profile.
example (θ : ℝ → ℝ) (a ρc : ℝ) : enclosedMass θ a ρc 0 = 0 := by simp [enclosedMass]

-- A flat, everywhere positive profile cannot meet the zero surface-pressure condition.
example (z : ℝ) : ¬ IsRegularProfile (fun _ => 1) z := by
  intro h
  exact one_ne_zero h.surface

-- Two distinct choices of central density give identical integrated surface masses.
example {θ : ℝ → ℝ} {z hc G m ρ₁ ρ₂ : ℝ} (h : IsRegularProfile θ z)
    (hh : 0 < hc) (hG : 0 < G) (hm : 0 < m) (h₁ : 0 < ρ₁) (h₂ : 0 < ρ₂) :
    enclosedMass θ (lengthScale (electronPressureCoeff hc m) G ρ₁) ρ₁ z =
      enclosedMass θ (lengthScale (electronPressureCoeff hc m) G ρ₂) ρ₂ z :=
  (chandrasekharMass_of_regularProfile h hh hG hm h₁).trans
    (chandrasekharMass_of_regularProfile h hh hG hm h₂).symm

-- The pressure coefficient, computed from its formula at `ℏc = m = 1` and `ρ = 1/(3π²)`,
-- gives the pressure `1/(12π²)`.
example : electronPressureCoeff 1 1 * (1 / (3 * π ^ 2)) ^ (4 / 3 : ℝ) = 1 / (12 * π ^ 2) := by
  have hx : 0 < 3 * π ^ 2 := by positivity
  have h : (3 * π ^ 2) ^ (4 / 3 : ℝ) = (3 * π ^ 2) ^ (1 / 3 : ℝ) * (3 * π ^ 2) := by
    rw [← Real.rpow_add_one hx.ne']
    norm_num
  have h3 : 0 < (3 * π ^ 2) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos hx _
  unfold electronPressureCoeff
  rw [Real.one_rpow, one_div (3 * π ^ 2), Real.inv_rpow hx.le, h]
  field_simp
  ring

-- With `ℏ = c = m = 1` and `ρ = 1/(3π²)`, the Fermi momentum is `1` and the kinetic pressure
-- integral is `8π/(3(2π)³) · 1/4 = 1/(12π²)`, matching the coefficient above.
example : (8 * π * 1 / (3 * (2 * π * 1) ^ 3)) *
      (∫ p in (0 : ℝ)..1 * (3 * π ^ 2 * (1 / (3 * π ^ 2) / 1)) ^ (1 / 3 : ℝ), p ^ 3) =
      1 / (12 * π ^ 2) := by
  have hu : (1 : ℝ) * (3 * π ^ 2 * (1 / (3 * π ^ 2) / 1)) ^ (1 / 3 : ℝ) = 1 := by
    rw [div_one, mul_one_div_cancel (by positivity), Real.one_rpow, one_mul]
  rw [hu, integral_pow]
  field_simp
  ring

-- The kinetic pressure identity at those values: the coefficient times `ρ^(4/3)` is the
-- integral.
example : electronPressureCoeff (1 * 1) 1 * (1 / (3 * π ^ 2)) ^ (4 / 3 : ℝ) =
    (8 * π * 1 / (3 * (2 * π * 1) ^ 3)) *
      (∫ p in (0 : ℝ)..1 * (3 * π ^ 2 * (1 / (3 * π ^ 2) / 1)) ^ (1 / 3 : ℝ), p ^ 3) :=
  (ultraRelativisticPressure one_pos one_pos one_pos (by positivity)).symm
