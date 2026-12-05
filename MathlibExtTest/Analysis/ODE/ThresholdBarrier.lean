/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.ThresholdBarrier
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv

/-! Tests for the threshold barrier on the logistic curve `f(t) = 1 / (1 + e^t)`, which solves
`f' = f (f - 1)` with `f(0) = 1/2`: in the band `1/2 < f ≤ 3/2` its derivative is at most
`f - 1/2`, so both forms of the barrier give `f(t) ≤ 1/2`, on `[0, 3]` and on `[0, ∞)`. -/

@[expose] public section

open Real Set

namespace MathlibExtTest.Analysis.ODE.ThresholdBarrier

open MathlibExt.Analysis.ODE.ThresholdBarrier

/-- The logistic curve `f(t) = 1 / (1 + e^t)` solves `f' = f (f - 1)`. -/
theorem hasDerivAt_logistic (t : ℝ) :
    HasDerivAt (fun x => (1 + exp x)⁻¹) ((1 + exp t)⁻¹ * ((1 + exp t)⁻¹ - 1)) t := by
  have hne : 1 + exp t ≠ 0 := by positivity
  have := ((hasDerivAt_exp t).const_add 1).fun_inv hne
  convert this using 1
  field_simp
  ring

/-- In the band `1/2 < y ≤ 3/2`, `y (y - 1) ≤ y - 1/2`. -/
theorem band_bound {y : ℝ} (h1 : 1 / 2 < y) (h2 : y ≤ 1 / 2 + 1) :
    y * (y - 1) ≤ 1 * (y - 1 / 2) := by
  nlinarith

/-- `f(t) ≤ 1/2` on `[0, 3]`, from the barrier on a bounded interval. -/
example : ∀ t ∈ Icc (0 : ℝ) 3, (1 + exp t)⁻¹ ≤ 1 / 2 :=
  le_of_deriv_le_mul_sub (f := fun x => (1 + exp x)⁻¹) (L := 1)
    (fun t _ => hasDerivAt_logistic t) (by norm_num) fun _ _ h1 h2 => band_bound h1 h2

/-- `f(t) ≤ 1/2` for every `t ≥ 0`, from the barrier on `[0, ∞)`. -/
example : ∀ t, 0 ≤ t → (1 + exp t)⁻¹ ≤ 1 / 2 :=
  le_of_deriv_le_mul_sub_Ici (f := fun x => (1 + exp x)⁻¹) (L := 1)
    (fun t _ => hasDerivAt_logistic t) (by norm_num) fun _ _ h1 h2 => band_bound h1 h2

end MathlibExtTest.Analysis.ODE.ThresholdBarrier
