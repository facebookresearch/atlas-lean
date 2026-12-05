/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Ecology.TwoPatchRandomInflation
import Mathlib.Tactic.NormNum

open MeasureTheory Filter Topology Set
open Domains.Biology.Ecology.TwoPatchPeriodicInflation (phaseFlow)
open Domains.Biology.Ecology.TwoPatchRandomInflation

namespace DomainsTest.Biology.Ecology.TwoPatchRandomInflation

-- Without dispersal (`m = 0`), the log-ratio drifts freely: `V(s) = v + s` along a phase with
-- `u = 1`.
example (s v : ℝ) : logRatioFlow 0 1 s v = v + s := by
  have h1 : (phaseFlow 0 0 1 s (Real.exp v, Real.exp (-v))).1 = Real.exp (v + s) := by
    simp only [phaseFlow, add_zero, neg_zero, zero_mul, Real.exp_zero, one_mul,
      zero_pow two_ne_zero, Real.sqrt_one, div_one]
    rw [← add_mul, Real.cosh_add_sinh, ← Real.exp_add, add_comm]
  have h2 : (phaseFlow 0 0 1 s (Real.exp v, Real.exp (-v))).2 = Real.exp (-(v + s)) := by
    simp only [phaseFlow, add_zero, neg_zero, zero_mul, Real.exp_zero, one_mul,
      zero_pow two_ne_zero, Real.sqrt_one, div_one, zero_sub, mul_neg]
    rw [← sub_eq_add_neg, ← sub_mul, Real.cosh_sub_sinh, ← Real.exp_add, neg_add, add_comm]
  rw [logRatioFlow, h1, h2, ← Real.exp_sub, Real.log_exp]
  ring

-- The hypotheses of the slow-switching theorem hold for `m = 1`, deterministic durations
-- `T > 0` and the log-ratio started at `0`.
private theorem dirac_hyps :
    (∀ T : ℝ, 0 < T → IsProbabilityMeasure (Measure.dirac T) ∧ Measure.dirac T (Iio 0) = 0 ∧
      Integrable (fun s : ℝ => s) (Measure.dirac T) ∧ ∫ s, s ∂(Measure.dirac T) = T) ∧
    (∀ T : ℝ, 0 < T → IsProbabilityMeasure (Measure.dirac (0 : ℝ)) ∧
      Measure.dirac (0 : ℝ) (Icc (-(Real.arsinh (1 / 1) / 2)) (Real.arsinh (1 / 1) / 2))ᶜ = 0) := by
  have ha : 0 ≤ Real.arsinh (1 / 1) / 2 :=
    div_nonneg (Real.arsinh_nonneg_iff.2 (by norm_num)) zero_le_two
  refine ⟨fun T hT => ⟨inferInstance, ?_, ?_, ?_⟩, fun T _ => ⟨inferInstance, ?_⟩⟩
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using hT.le)]
  · exact integrable_dirac (by simp)
  · rw [integral_dirac]
  · rw [Measure.dirac_apply, Set.indicator_of_notMem (by simpa using ha)]

-- With deterministic durations `T` and the log-ratio started at `0`, the average of equation (42)
-- tends to `√2 - 1 - ε` as `T → ∞`.
example (ε : ℝ) : Tendsto (fun T => randomSwitchingRate ε 1 (Measure.dirac T)
    (Measure.dirac 0)) atTop (𝓝 (√(1 + 1 ^ 2) - 1 - ε)) :=
  (tendsto_randomSwitchingRate_atTop one_pos dirac_hyps.1 dirac_hyps.2).1

-- For `ε = 1/4`, `m = 1 < (1 - ε²) / (2ε) = 15/8`, so that average is eventually positive.
example : ∀ᶠ T in atTop, 0 < randomSwitchingRate (1 / 4) 1 (Measure.dirac T) (Measure.dirac 0) :=
  (tendsto_randomSwitchingRate_atTop one_pos dirac_hyps.1 dirac_hyps.2).2 (by norm_num)

end DomainsTest.Biology.Ecology.TwoPatchRandomInflation
