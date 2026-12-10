/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ClassicalMechanics.AbsorbedPower
import Mathlib.Tactic.NormNum

/-!
# Absorbed power and half-power width checks

Concrete consumers of `PhyslibExt.ClassicalMechanics.AbsorbedPower`.

## i. Overview

At `m = 2`, `ω₀ = 3`, `γ = 1` and `F₀ = 2`, the oscillator equation holds at
`t = 0` for driving frequency `ω = 1`; input and dissipated mean powers agree
over `0..2π`; the resonant power is `1`; the power at `ω = 1` is strictly below
resonance; both half-power frequencies `(√37+1)/2` and `(√37-1)/2` carry power
`1/2`; `ω = 1` is not a half-power frequency; and the half-power width, product
and relative width are `1`, `9` and `1/3`.

## ii. Key results

Introduces the test-only steady-state function `Xtest` and concrete instances of
`PhyslibExt.Physics.dampedOscillator_absorbedPower`; no reusable results.

## iii. Table of contents

- A. Concrete checks

## iv. References

- `PhyslibExt.ClassicalMechanics.AbsorbedPower`
-/

namespace PhyslibExtTest.ClassicalMechanics.AbsorbedPower

/-! ## A. Concrete checks -/

/-- Steady-state solution at the test instance with `ω = 1`. -/
private noncomputable def Xtest : ℝ → ℝ := fun t => ((((2 : ℝ) : ℂ) /
  (((2 : ℝ) : ℂ) * ((((3 : ℝ) : ℂ) ^ 2 - (((1 : ℝ) : ℂ)) ^ 2 +
    Complex.I * ((1 : ℝ) : ℂ) * ((1 : ℝ) : ℂ)))) *
  Complex.exp (Complex.I * ((1 : ℝ) : ℂ) * ((t : ℝ) : ℂ)))).re

/-- At the test instance with `ω = 1`, the oscillator equation holds at `t = 0`. -/
theorem ode_at_zero :
    2 * deriv (deriv Xtest) 0 + 2 * deriv Xtest 0 + 2 * 3 ^ 2 * Xtest 0 = 2 := by
  obtain ⟨hA, -, -, -, -, -, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h := (hA 1 one_pos).1 0
  rw [mul_zero, Real.cos_zero, mul_one] at h
  exact h

/-- At the test instance with `ω = 1`, input and dissipated mean powers agree over `0..2π`. -/
theorem mean_power_balance :
    (⨍ t in (0 : ℝ)..(0 + 2 * Real.pi / 1),
        2 * Real.cos (1 * t) * deriv Xtest t) =
        2 * 1 * (⨍ t in (0 : ℝ)..(0 + 2 * Real.pi / 1), (deriv Xtest t) ^ 2) ∧
      2 * 1 * (⨍ t in (0 : ℝ)..(0 + 2 * Real.pi / 1), (deriv Xtest t) ^ 2) =
        (2 : ℝ) ^ 2 / (2 * 2) * (1 * 1 ^ 2) /
          ((3 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * 1 ^ 2) := by
  obtain ⟨hA, -, -, -, -, -, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  exact (hA 1 one_pos).2 0

/-- At the test instance, the resonant power is `1`. -/
theorem resonance_value :
    (2 : ℝ) ^ 2 / (2 * 2) * (1 * 3 ^ 2) / ((3 ^ 2 - 3 ^ 2) ^ 2 + 1 ^ 2 * 3 ^ 2)
      = 1 := by
  obtain ⟨-, hB, -, -, -, -, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ 2 / (2 * 2 * 1) = 1 := by norm_num
  rw [h1] at hB
  exact hB

/-- At the test instance, the power at `ω = 1` is below the resonant power. -/
theorem off_resonance_below :
    (2 : ℝ) ^ 2 / (2 * 2) * (1 * 1 ^ 2) / ((3 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * 1 ^ 2)
      < 1 := by
  obtain ⟨-, hB, hC, -, -, -, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ 2 / (2 * 2 * 1) = 1 := by norm_num
  rw [h1] at hB
  obtain ⟨hle, heq⟩ := hC 1 one_pos
  have hne : (2 : ℝ) ^ 2 / (2 * 2) * (1 * 1 ^ 2) /
        ((3 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * 1 ^ 2) ≠
      (2 : ℝ) ^ 2 / (2 * 2) * (1 * 3 ^ 2) /
        ((3 ^ 2 - 3 ^ 2) ^ 2 + 1 ^ 2 * 3 ^ 2) := by
    intro hcon
    have h13 := heq.mp hcon
    norm_num at h13
  have hlt := lt_of_le_of_ne hle hne
  rw [hB] at hlt
  exact hlt

/-- At the test instance, the upper half-power frequency carries half the power. -/
theorem half_power_upper :
    (2 : ℝ) ^ 2 / (2 * 2) * (1 * ((Real.sqrt 37 + 1) / 2) ^ 2) /
        ((3 ^ 2 - ((Real.sqrt 37 + 1) / 2) ^ 2) ^ 2 +
          1 ^ 2 * ((Real.sqrt 37 + 1) / 2) ^ 2) = 1 / 2 := by
  obtain ⟨-, hB, -, hD1, hD2, hE, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ 2 / (2 * 2 * 1) = 1 := by norm_num
  rw [h1] at hB
  have hS : (1 : ℝ) ^ 2 + 4 * 3 ^ 2 = 37 := by norm_num
  have hPpos : 0 < (Real.sqrt ((1 : ℝ) ^ 2 + 4 * 3 ^ 2) + 1) / 2 :=
    lt_trans hD1 hD2
  have hhalf := (hE _ hPpos).mpr (Or.inr rfl)
  rw [hB] at hhalf
  rw [hS] at hhalf
  exact hhalf

/-- At the test instance, the lower half-power frequency carries half the power. -/
theorem half_power_lower :
    (2 : ℝ) ^ 2 / (2 * 2) * (1 * ((Real.sqrt 37 - 1) / 2) ^ 2) /
        ((3 ^ 2 - ((Real.sqrt 37 - 1) / 2) ^ 2) ^ 2 +
          1 ^ 2 * ((Real.sqrt 37 - 1) / 2) ^ 2) = 1 / 2 := by
  obtain ⟨-, hB, -, hD1, -, hE, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ 2 / (2 * 2 * 1) = 1 := by norm_num
  rw [h1] at hB
  have hS : (1 : ℝ) ^ 2 + 4 * 3 ^ 2 = 37 := by norm_num
  have hMpos : 0 < (Real.sqrt ((1 : ℝ) ^ 2 + 4 * 3 ^ 2) - 1) / 2 := hD1
  have hhalf := (hE _ hMpos).mpr (Or.inl rfl)
  rw [hB] at hhalf
  rw [hS] at hhalf
  exact hhalf

/-- At the test instance, `ω = 1` is not a half-power frequency. -/
theorem one_not_half_power :
    (2 : ℝ) ^ 2 / (2 * 2) * (1 * 1 ^ 2) / ((3 ^ 2 - 1 ^ 2) ^ 2 + 1 ^ 2 * 1 ^ 2) ≠
      1 / 2 := by
  obtain ⟨-, hB, -, -, -, hE, -, -, -⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have h1 : (2 : ℝ) ^ 2 / (2 * 2 * 1) = 1 := by norm_num
  rw [h1] at hB
  intro hcon
  have hdisj := (hE 1 one_pos).mp (by rw [hB]; exact hcon)
  have hS : (1 : ℝ) ^ 2 + 4 * 3 ^ 2 = 37 := by norm_num
  rw [hS] at hdisj
  rcases hdisj with h | h
  · have h37 : Real.sqrt 37 = 3 := by linarith
    have hsq := congrArg (fun x : ℝ => x ^ 2) h37
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq
  · have h37 : Real.sqrt 37 = 1 := by linarith
    have hsq := congrArg (fun x : ℝ => x ^ 2) h37
    rw [Real.sq_sqrt (by norm_num)] at hsq
    norm_num at hsq

/-- At the test instance, the half-power width, product and relative width. -/
theorem width_product_relative :
    ((Real.sqrt 37 + 1) / 2 - (Real.sqrt 37 - 1) / 2 : ℝ) = 1 ∧
      ((Real.sqrt 37 + 1) / 2 * ((Real.sqrt 37 - 1) / 2 : ℝ)) = 9 ∧
      (((Real.sqrt 37 + 1) / 2 - (Real.sqrt 37 - 1) / 2 : ℝ)) / 3 = 1 / 3 := by
  obtain ⟨-, -, -, -, -, -, hF, hG, hH⟩ :=
    PhyslibExt.Physics.dampedOscillator_absorbedPower 2 3 1 2 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hS : (1 : ℝ) ^ 2 + 4 * 3 ^ 2 = 37 := by norm_num
  rw [hS] at hF hG hH
  have h9 : (3 : ℝ) ^ 2 = 9 := by norm_num
  rw [h9] at hG
  have hQ : (1 : ℝ) / (3 / 1) = 1 / 3 := by norm_num
  rw [hQ] at hH
  exact ⟨hF, hG, hH⟩

end PhyslibExtTest.ClassicalMechanics.AbsorbedPower
