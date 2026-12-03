/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Tests for the Brownian reflection principle

The marginal equality gives an expectation identity. The joint tests distinguish the barrier
from the terminal threshold and cover the zero-barrier boundary without coordinate measurability.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs

example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hBm : ∀ t, Measurable (B t))
    (hcont : ∀ ω, Continuous fun t ↦ B t ω) {t : ℝ≥0} (ht : 0 < t)
    (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ x, f x ∂P.map (fun ω ↦ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω)) =
      ∫ ω, f |B t ω| ∂P := by
  rw [MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.map_iSup_eq_map_abs
    hB hBm hcont ht]
  exact integral_map ((continuous_abs.measurable.comp (hBm t)).aemeasurable)
    hf.aestronglyMeasurable

-- Distinct barrier and terminal thresholds: the reflected endpoint is 5, not 2.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun s ↦ B s ω) {t : ℝ≥0} (ht : 0 < t) :
    P {ω | 2 ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω ≤ -1} = P {ω | 5 ≤ B t ω} := by
  simpa only [show (2 : ℝ) * 2 - (-1) = 5 by norm_num] using
    MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle
      hB hc ht (a := 2) (b := -1) (by norm_num) (by norm_num)

-- At barrier zero the reflected tail is the Gaussian upper tail at the opposite endpoint.
example {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}
    (hB : IsBrownianReal B P) (hc : ∀ ω, Continuous fun s ↦ B s ω) {t : ℝ≥0} (ht : 0 < t)
    {u : ℝ} (hu : 0 ≤ u) :
    P {ω | 0 ≤ ⨆ s : Set.Icc (0 : ℝ≥0) t, B s ω ∧ B t ω ≤ -u} = P {ω | u ≤ B t ω} := by
  simpa only [mul_zero, zero_sub, neg_neg] using
    MathlibExt.Probability.BrownianStrongMarkovWanted.IsBrownianReal.reflection_principle
      hB hc ht (a := 0) (b := -u) le_rfl (neg_nonpos.mpr hu)

end MathlibExtTest.Probability.Process.BrownianStrongMarkovMapISupEqMapAbs
