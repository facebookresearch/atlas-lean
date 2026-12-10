/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.MeasureTheory.Function.LpNormPairing

open MeasureTheory
open scoped ENNReal

-- On a unit point mass the norming function must cancel the phase of the constant i.
example : ∃ h : Unit → ℂ, MemLp h ∞ (Measure.dirac ()) ∧
    lpNorm h ∞ (Measure.dirac ()) ≤ 1 ∧ (∫ x, Complex.I * h x ∂Measure.dirac ()) = 1 := by
  have hf : MemLp (fun _ : Unit ↦ Complex.I) 1 (Measure.dirac ()) := memLp_const _
  simpa using hf.exists_integral_mul_eq_lpNorm (q := ∞) (by simp)

-- The self-conjugate exponent 2 gives the value 3 for the constant -3, not -3.
example : sSup {r : ℝ | ∃ h : Unit → ℝ, MemLp h 2 (Measure.dirac ()) ∧
    lpNorm h 2 (Measure.dirac ()) ≤ 1 ∧ ‖∫ x, (-3 : ℝ) * h x ∂Measure.dirac ()‖ = r} = 3 := by
  have hf : MemLp (fun _ : Unit ↦ (-3 : ℝ)) 2 (Measure.dirac ()) := memLp_const _
  convert (hf.lpNorm_eq_sSup_integral_mul (q := 2) (by norm_num)).symm using 1
  norm_num

-- At the endpoint the L¹ embedding into the dual of L∞ preserves distances for any measure.
example {X : Type*} [MeasurableSpace X] (μ : Measure X) (f g : Lp ℂ 1 μ) :
    dist ((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 1 ∞ f)
      ((ContinuousLinearMap.mul ℂ ℂ).lpPairing μ 1 ∞ g) = dist f g :=
  (Lp.isometry_mul_lpPairing (𝕜 := ℂ) (μ := μ) (p := 1) (q := ∞) (by simp)).dist_eq f g
