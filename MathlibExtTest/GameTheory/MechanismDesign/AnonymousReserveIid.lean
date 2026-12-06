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
open MathlibExt.Probability.OrderStatistics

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

/-! ### The witness law at its cutoff -/

-- Every witness CDF vanishes at the cutoff `1`.
example (N : ℕ) : witnessLaw N (Set.Iic 1) = 0 := by
  rw [witnessLaw_Iic, witnessCDFFun_of_le_one N le_rfl, ENNReal.ofReal_zero]

-- With one bidder the CDF is `1 - 1/x` above the cutoff: `1/2` at `2`.
example : witnessLaw 0 (Set.Iic 2) = ENNReal.ofReal (1 / 2) := by
  rw [witnessLaw_Iic, witnessCDFFun, max_eq_left (by norm_num : (1 : ℝ) ≤ 2)]
  norm_num

/-! ### The second-highest tail -/

-- One bidder: the second-highest bid is `0`, so its tail vanishes at every `t ≥ 0`.
example : witnessTail 0 2 = 0 ∧ Measure.pi (witness 0) {b | 2 < secondHighestBid b} = 0 := by
  have h : witnessTail 0 2 = 0 := by unfold witnessTail; ring
  exact ⟨h, by rw [pi_witness_lt_secondHighestBid 0 (by norm_num), h, ENNReal.ofReal_zero]⟩

-- Negative thresholds are excluded: with one bidder the formula gives `0` at `t = -1`, but the
-- second-highest bid `0` exceeds `-1` with probability `1`.
example : witnessTail 0 (-1) = 0 ∧
    Measure.pi (witness 0) {b | (-1 : ℝ) < secondHighestBid b} = 1 := by
  refine ⟨by unfold witnessTail; ring, ?_⟩
  have h : {b : Fin 1 → ℝ | (-1 : ℝ) < secondHighestBid b} = Set.univ :=
    Set.eq_univ_of_forall fun b => lt_of_lt_of_le (by norm_num) (secondHighestBid_nonneg b)
  rw [h, measure_univ]

-- With two bidders the formula is right at `t = -1`: both values are at least `1`.
example : witnessTail 1 (-1) = 1 := by
  rw [witnessTail, witnessCDFFun_of_le_one 1 (by norm_num)]
  norm_num

/-! ### Admissibility excludes `AP = 0` -/

-- One bidder whose value is `0`: a probability law of nonnegative values, but every common
-- price earns `0`, so `AP = 0` and the ratio `AR/AP` is not admissible.
example : (∀ i : Fin 1, IsProbabilityMeasure ((fun _ => Measure.dirac (0 : ℝ)) i)) ∧
    (∀ i : Fin 1, (fun _ => Measure.dirac (0 : ℝ)) i (Set.Iio 0) = 0) ∧
    anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 ∧
    ¬ IsAdmissible (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) := by
  have hAP : anonymousPricingBenchmark (fun _ : Fin 1 => Measure.dirac (0 : ℝ)) = 0 := by
    refine le_antisymm (iSup₂_le fun p hp => ?_) zero_le
    rw [ofReal_integral_anonymousReceipt _ hp]
    rcases hp.lt_or_eq with hp | rfl
    · rw [pi_le_highestBid _ hp]
      simp [Measure.dirac_apply' _ measurableSet_Iio, hp]
    · simp
  refine ⟨fun _ => inferInstance, fun _ => by simp, hAP, fun h => h.2.2.1 hAP⟩
