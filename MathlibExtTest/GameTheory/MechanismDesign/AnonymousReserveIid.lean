/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveIid
import Mathlib.Analysis.Real.Pi.Bounds

/-! # Checks for the i.i.d. sharpness of `π²/6` -/

open MeasureTheory Filter Topology Real
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

example : anonymousPricingBenchmark (witness 4) = 1 := anonymousPricingBenchmark_witness 4

example : sSup generalRatios = ENNReal.ofReal (π ^ 2 / 6) ∧
    sSup iidRatios = ENNReal.ofReal (π ^ 2 / 6) :=
  ⟨sSup_generalRatios, sSup_iidRatios⟩

-- Anonymous reserve is not dominated by anonymous pricing.
example : ∃ N, anonymousPricingBenchmark (witness N) < anonymousReserveBenchmark (witness N) := by
  have hgt : (1 : ℝ≥0∞) < ENNReal.ofReal (π ^ 2 / 6) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    nlinarith [Real.pi_gt_three]
  obtain ⟨N, hN⟩ := (tendsto_anonymousReserveBenchmark_witness.eventually (lt_mem_nhds hgt)).exists
  exact ⟨N, by rwa [anonymousPricingBenchmark_witness]⟩

-- No constant below `π²/6` bounds the ratio, even for i.i.d. bidders.
example (c : ℝ≥0∞) (hc : c < ENNReal.ofReal (π ^ 2 / 6)) :
    ¬ ∀ N, anonymousReserveBenchmark (witness N) ≤ c * anonymousPricingBenchmark (witness N) := by
  intro h
  have : ENNReal.ofReal (π ^ 2 / 6) ≤ c :=
    le_of_tendsto' tendsto_anonymousReserveBenchmark_witness fun N => by
      simpa [anonymousPricingBenchmark_witness] using h N
  exact absurd hc (not_lt.2 this)
