/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.KeyfitzEntropy
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Constant mortality

With a positive constant mortality rate, life expectancy at birth is the reciprocal of that
rate. The survival function is obtained by integrating the constant rate in its exponent.
-/

public section

namespace Domains.Biology.Ecology.KeyfitzEntropy

open MeasureTheory Real
open WantedExt.Biology.Ecology.KeyfitzEntropyWanted

/-- **Life expectancy at constant mortality.** For a constant mortality rate `c > 0`, life
expectancy is `c⁻¹`. -/
theorem lifeExpectancy_survival_const {c : ℝ} (hc : 0 < c) :
    lifeExpectancy (survival (fun _ => c)) = c⁻¹ := by
  simp only [lifeExpectancy, survival, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have h : (fun x : ℝ => exp (-(x * c))) = fun x => exp (-c * x) := by
    funext x
    rw [neg_mul, mul_comm c x]
  rw [h, integral_exp_mul_Ioi (neg_lt_zero.mpr hc) 0]
  simp [div_eq_mul_inv]

end Domains.Biology.Ecology.KeyfitzEntropy
