/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Statistics.Survival.ExtendedHazard
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-! Tests of the hazard of a random time in `[0, ∞]`: a time that is never finite has zero hazard
quotients and hazard zero at every time, so `hazard` takes the value `0`; under the zero measure
every quotient is `0`. -/

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.Survival
open scoped ENNReal

namespace MathlibExtTest.Probability.Statistics.Survival.ExtendedHazard

-- An individual who never has the event contributes no events: the quotient vanishes.
example (μ : Measure ℝ) (t h : ℝ) : hazardQuotient μ (fun _ : ℝ => (∞ : ℝ≥0∞)) t h = 0 :=
  hazardQuotient_of_forall_eq_top (fun _ => rfl) t h

-- Its hazard exists and is zero at every time, including negative times.
example (μ : Measure ℝ) : HasHazardAt μ (fun _ : ℝ => (∞ : ℝ≥0∞)) (-1) 0 :=
  hasHazardAt_zero_of_forall_eq_top (fun _ => rfl) (-1)

example (μ : Measure ℝ) (t : ℝ) : hazard μ (fun _ : ℝ => (∞ : ℝ≥0∞)) t = 0 :=
  (hasHazardAt_zero_of_forall_eq_top (fun _ => rfl) t).hazard_eq

-- Under the zero measure the conditional probability, hence every quotient, is `0`.
example (T : ℝ → ℝ≥0∞) (t h : ℝ) : hazardQuotient (0 : Measure ℝ) T t h = 0 := by
  simp [hazardQuotient, ProbabilityTheory.cond, measureReal_def]

end MathlibExtTest.Probability.Statistics.Survival.ExtendedHazard
