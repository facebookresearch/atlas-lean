/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.NormNum
import PhyslibExt.Instrumentation.HahnSpinEcho

/-! # Hahn spin echo edge cases -/

open Complex MeasureTheory
open WantedExt.Physics (hahn_spin_echo)

namespace PhyslibExtTest.Instrumentation.HahnSpinEcho

/-- The spin evolution for a pulse delay of one, using the reflected value at the pulse itself. -/
private noncomputable def spin (δ t : ℝ) : ℂ :=
  if t < 1 then exp (↑(δ * t) * I)
  else (starRingEnd ℂ) (exp (↑δ * I)) * exp (↑(δ * (t - 1)) * I)

private theorem spin_at_pulse (δ : ℝ) : spin δ 1 = (starRingEnd ℂ) (exp (↑δ * I)) := by
  simp [spin]

/-- For `τ = 1` and detuning `π / 2`, the pulse gives `-I` rather than the unreversed `I`.
The endpoint symmetry compares times `1` and `3`, and both the spin and the Dirac ensemble
refocus to `1` at time `2`. Taking `T₂ = 2` makes the damped peak strictly smaller than `1`. -/
example :
    let δ₀ := Real.pi / 2
    let μ := Measure.dirac δ₀
    (∫ δ, spin δ 1 ∂μ) = -I ∧
      ‖∫ δ, spin δ 3 ∂μ‖ = ‖∫ δ, spin δ 1 ∂μ‖ ∧
      spin δ₀ 2 = 1 ∧ (∫ δ, spin δ 2 ∂μ) = 1 ∧
      ‖∫ δ, (↑(Real.exp (-1)) : ℂ) * spin δ 2 ∂μ‖ = Real.exp (-1) ∧ Real.exp (-1) < 1 := by
  dsimp only
  have echo := hahn_spin_echo (τ := 1) (T₂ := 2) (by norm_num) (by norm_num)
    (Measure.dirac (Real.pi / 2)) spin (fun δ t _ ht ↦ ite_eq_left ht)
    (fun δ ↦ by simpa only [mul_one] using spin_at_pulse δ)
    (fun δ t ht ↦ by rw [spin_at_pulse, spin, ite_eq_right (not_lt_of_ge ht)])
  refine ⟨?_, ?_, ?_, ?_, ?_, Real.exp_lt_one_iff.mpr (by norm_num)⟩
  · have hpost := echo.2.2.2.1 1 le_rfl
    dsimp only at hpost
    rw [hpost, integral_dirac]
    have hphase : -(↑Real.pi : ℂ) / 2 = ↑(Real.pi / 2 * (1 - 2 * 1)) := by
      push_cast
      ring
    rw [← hphase]
    exact Complex.exp_neg_pi_div_two_mul_I
  · have hsymm := (echo.2.2.2.2.1 1 zero_le_one le_rfl).1
    have hright : (2 * 1 + 1 : ℝ) = 3 := by norm_num
    have hleft : (2 * 1 - 1 : ℝ) = 1 := by norm_num
    simpa only [hright, hleft] using hsymm
  · simpa only [mul_one] using echo.2.1 (Real.pi / 2)
  · simpa only [mul_one] using echo.2.2.1.1
  · have hexponent : (-2 / 2 : ℝ) = -1 := by norm_num
    simpa only [mul_one, hexponent] using echo.2.2.2.2.2

end PhyslibExtTest.Instrumentation.HahnSpinEcho
