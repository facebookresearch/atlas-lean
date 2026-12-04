/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.AnonymousReserveRevenue

/-! # Checks for the anonymous reserve upper bound

The receipt on a concrete profile, the bound for arbitrary independent laws, and its
real-valued form when anonymous pricing has finite benchmark.
-/

open MeasureTheory Real
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- On bids `(5, 4)` with reserve `2` the winner pays the second bid `4`.
example : secondHighestBid (![5, 4] : Fin 2 → ℝ) = 4 := by
  rw [← max_zero_vickreyPrice, vickreyPrice_finTwo]; norm_num

example : reserveReceipt 2 (![5, 4] : Fin 2 → ℝ) = 4 := by
  rw [reserveReceipt_finTwo]; norm_num

-- The upper bound for any three independent laws.
example (μ : Fin 3 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] :
    anonymousReserveBenchmark μ ≤ ENNReal.ofReal (π ^ 2 / 6) * anonymousPricingBenchmark μ :=
  anonymousReserveBenchmark_le μ

-- With finite anonymous pricing benchmark the Bochner integral is a genuine expectation.
example (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : anonymousPricingBenchmark μ ≠ ⊤) :
    Integrable (reserveReceipt 1) (Measure.pi μ) ∧
      ∫ b, reserveReceipt 1 b ∂Measure.pi μ ≤ π ^ 2 / 6 * (anonymousPricingBenchmark μ).toReal :=
  ⟨integrable_reserveReceipt μ h zero_le_one, integral_reserveReceipt_le μ h zero_le_one⟩

-- The two preparatory bounds under the normalization `AP ≤ 1`.
example (μ : Fin 2 → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (h : anonymousPricingBenchmark μ ≤ 1) :
    (1 - 1 / 3 : ℝ) ≤ ∏ i, (μ i (Set.Iio 3)).toReal ∧
      Measure.pi μ {b | 3 < secondHighestBid b} ≤ ENNReal.ofReal (tailBound (1 / 3)) :=
  ⟨one_sub_div_le_prod_of_benchmark_le μ zero_le_one (by simpa using h) (by norm_num),
    pi_lt_secondHighestBid_le_of_benchmark_le μ one_pos (by simpa using h) (by norm_num)⟩
