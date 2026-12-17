/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Survival.CoxClockLaw
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.Bounded
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

namespace MathlibExtTest.Probability.Survival.CoxClockLaw

example : expMeasure 1 {e | ENNReal.ofReal 3 < coxFirstPoint (fun _ => 2) e} =
    ENNReal.ofReal (Real.exp (-6)) := by
  have h := expMeasure_one_cox_tail (r := fun _ => 2) (T := 3) (C := 2) measurable_const
    (fun _ => by norm_num) (fun _ => le_rfl) (by norm_num)
  norm_num [integratedIntensity, intervalIntegral.integral_const] at h ⊢
  exact h

example : IntervalIntegrable (fun _ : ℝ => (2 : ℝ)) volume 1 (-2) :=
  intervalIntegrable_of_measurable_bounded_nonneg (C := 2) measurable_const
    (fun _ => by norm_num) (fun _ => le_rfl) 1 (-2)

-- A pure-death event must not count as a division, even with a nonzero payoff.
open scoped Classical in
example :
    (∫⁻ p : ℝ × ℝ,
      (if coxFirstPoint (fun _ => 2) p.1 ≤ ENNReal.ofReal 5 ∧ p.2 * 2 < 0
        then (7 : ℝ≥0∞) else 0) ∂(expMeasure 1).prod (volume.restrict (Icc (0 : ℝ) 1))) = 0 := by
  have h := lintegral_marked_clock (b := fun _ => 0) (d := fun _ => 2) (C := 2) (T := 5)
    measurable_const measurable_const (fun _ => le_rfl) (fun _ => by norm_num)
    (fun _ => by norm_num) (by norm_num) (φ := fun _ => 7) measurable_const
  have hrate : (fun _ : ℝ => (0 : ℝ)) + (fun _ => 2) = fun _ => 2 := by
    funext s
    exact zero_add 2
  simpa only [hrate, zero_add, zero_mul, ENNReal.ofReal_zero, lintegral_zero] using h

end MathlibExtTest.Probability.Survival.CoxClockLaw
