/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.BidOrderStatistics
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Checks for the highest and second-highest bids

A tie for the top counts twice; a single bidder has no second bid; the second-order bound
applies to arbitrary, nonidentical marginal CDF values.
-/

open MeasureTheory
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

-- A tie at the top: the second-highest bid exceeds `x ≥ 0` iff the common top bid does.
example {x : ℝ} (hx : 0 ≤ x) : x < secondHighestBid (![2, 2] : Fin 2 → ℝ) ↔ x < 2 := by
  rw [lt_secondHighestBid_iff hx]
  constructor
  · rintro ⟨i, j, -, hi, -⟩
    fin_cases i <;> simpa using hi
  · intro h
    exact ⟨0, 1, by decide, by simpa using h, by simpa using h⟩

-- One bidder: no second bid, whatever the law.
example (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    Measure.pi (fun _ : Fin 1 => ν) {b | 0 < secondHighestBid b} = 0 := by
  rw [pi_lt_secondHighestBid_eq _ le_rfl]
  simp

-- The product formula for the highest bid at a positive price, under a point mass.
example : Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ)) {b | highestBid b < 3} = 0 := by
  rw [pi_highestBid_lt _ (by norm_num)]
  simp [Measure.dirac_apply' _ measurableSet_Iio]

-- The second-order bound with three different marginal CDF values.
example : (1 / 2 : ℝ) * (1 - Real.log (1 / 2)) ≤
    (∏ i, (![3 / 4, 4 / 5, 1] : Fin 3 → ℝ) i) +
      ∑ i, (1 - (![3 / 4, 4 / 5, 1] : Fin 3 → ℝ) i) *
        ∏ j ∈ Finset.univ.erase i, (![3 / 4, 4 / 5, 1] : Fin 3 → ℝ) j :=
  le_prod_add_sum_of_le_prod _ (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (by norm_num)
    (by simp [Fin.prod_univ_three]; norm_num)
