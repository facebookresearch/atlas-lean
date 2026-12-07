/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.MeasureTheory.Integral.IntervalIntegral.UnitIntervalLimit
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Tests for integrals over unit intervals of a convergent function

* The integrals of the constant `3` over the unit intervals tend to `3`.
* For `f(t) = 1 + exp(-t)`, which tends to `1`, the integrals over `[n, n + 1]` tend to `1`.
-/

open Filter Topology

namespace MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.UnitIntervalLimit

/-- The integrals of the constant `3` over the unit intervals `[n, n + 1]` tend to `3`. -/
example : Tendsto (fun n : ℕ => ∫ _ in (n : ℝ)..(n + 1), (3 : ℝ)) atTop (𝓝 3) :=
  MathlibExt.tendsto_intervalIntegral_nat_add_one_of_tendsto continuous_const tendsto_const_nhds

/-- For `f(t) = 1 + exp(-t)` the integrals over `[n, n + 1]` tend to `1`. -/
example : Tendsto (fun n : ℕ => ∫ s in (n : ℝ)..(n + 1), (1 + Real.exp (-s))) atTop (𝓝 1) := by
  have h : Tendsto (fun s : ℝ => 1 + Real.exp (-s)) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)
  rw [add_zero] at h
  exact MathlibExt.tendsto_intervalIntegral_nat_add_one_of_tendsto
    (continuous_const.add (Real.continuous_exp.comp continuous_neg)) h

end MathlibExtTest.MeasureTheory.Integral.IntervalIntegral.UnitIntervalLimit
