/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark

/-! # Checks for the best anonymous reserve in the four-buyer instance

The benchmark is attained at the fixed value `v₃`. A reserve just above `v₃` loses the sure sale
and earns strictly less, so the tie (a reserve equal to the value sells) matters. Strictly above
every finite top the second-highest tail is `0` while the expected receipt is `r / (r + 1)`,
positive and below `1`: the tail supremum `1` is approached, never attained, and lies below the
attained global maximum.
-/

open MeasureTheory Set
open scoped ENNReal
open MathlibExt.GameTheory.MechanismDesign.SingleItemPricing

namespace MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark

-- Positive: the benchmark is attained at `v₃`.
example : ∃ r, 0 ≤ r ∧ anonymousReserveRevenue jinFourLaws r =
    anonymousReserveBenchmark jinFourLaws :=
  ⟨7231 / 10000, by norm_num, by
    rw [jinFour_anonymousReserveRevenue_eq (by norm_num), jinFour_anonymousReserveBenchmark_eq]⟩

-- Positive: it lies strictly between `1` and `1.00005`, so it exceeds `1` and rounds to the
-- published `1.0000`.
example : ENNReal.ofReal 1 < anonymousReserveBenchmark jinFourLaws ∧
    anonymousReserveBenchmark jinFourLaws < ENNReal.ofReal (100005 / 100000) :=
  ⟨lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
    jinFour_anonymousReserveBenchmark_mem.1,
   lt_trans jinFour_anonymousReserveBenchmark_mem.2
    ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))⟩

-- Tie control: a reserve just above the fixed value `v₃` earns strictly less.
example : anonymousReserveRevenue jinFourLaws (7232 / 10000) <
    anonymousReserveBenchmark jinFourLaws :=
  jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

-- Tie control at the other tops: the reserves `v₂` and `v₁` are not optimal.
example : anonymousReserveRevenue jinFourLaws (97 / 100) <
    anonymousReserveBenchmark jinFourLaws :=
  jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

example : anonymousReserveRevenue jinFourLaws (1157 / 625) <
    anonymousReserveBenchmark jinFourLaws :=
  jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)

-- Limit control: above every top the second-highest tail is zero but the revenue is not.
example : Measure.pi jinFourLaws {b | 2 < secondHighestBid b} = 0 ∧
    anonymousReserveRevenue jinFourLaws 2 = ENNReal.ofReal (2 / 3) := by
  refine ⟨jinFour_secondTail_high (by norm_num), ?_⟩
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

-- Limit control: reserves far above the tops approach `1` but never reach the benchmark.
example : anonymousReserveRevenue jinFourLaws 999 = ENNReal.ofReal (999 / 1000) ∧
    anonymousReserveRevenue jinFourLaws 999 < anonymousReserveBenchmark jinFourLaws := by
  refine ⟨?_, jinFour_anonymousReserveRevenue_lt_of_gt (by norm_num)⟩
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]
  norm_num

-- Global maximum versus tail limit: the benchmark is attained at a finite top, every reserve
-- strictly above the finite tops earns less than `1`, and `1` is strictly below the benchmark.
example : (∃ r, 0 ≤ r ∧
      anonymousReserveRevenue jinFourLaws r = anonymousReserveBenchmark jinFourLaws) ∧
    (∀ r, 1157 / 625 < r → anonymousReserveRevenue jinFourLaws r < 1) ∧
    (1 : ℝ≥0∞) < anonymousReserveBenchmark jinFourLaws := by
  refine ⟨⟨7231 / 10000, by norm_num, ?_⟩, fun r hr => ?_, ?_⟩
  · rw [jinFour_anonymousReserveRevenue_eq (by norm_num), jinFour_anonymousReserveBenchmark_eq]
  · rw [jinFour_anonymousReserveRevenue_of_gt_top hr, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff one_pos]
    exact (div_lt_one (by linarith)).2 (by linarith)
  · rw [← ENNReal.ofReal_one]
    exact lt_trans ((ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num))
      jinFour_anonymousReserveBenchmark_mem.1

-- The tail limit `1` is approached: for every `ε > 0` some reserve above the tops earns more
-- than `1 - ε`.
example {ε : ℝ} (hε : 0 < ε) : ∃ r, 1157 / 625 < r ∧
    ENNReal.ofReal (1 - ε) < anonymousReserveRevenue jinFourLaws r := by
  have hinv : 0 < 1 / ε := by positivity
  have hmul : ε * (1 / ε) = 1 := by field_simp
  refine ⟨1 / ε + 2, by linarith, ?_⟩
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by linarith),
    ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) (by linarith)),
    lt_div_iff₀ (by linarith)]
  nlinarith

-- The shifted equal-revenue law, not the classical Pareto law: above the tops the reserve `3`
-- earns `3/4` in expectation, below the Pareto value `1` and below the price `3` itself.
example : anonymousReserveRevenue jinFourLaws 3 = ENNReal.ofReal (3 / 4) ∧
    anonymousReserveRevenue jinFourLaws 3 < ENNReal.ofReal 1 ∧
    anonymousReserveRevenue jinFourLaws 3 < ENNReal.ofReal 3 := by
  rw [jinFour_anonymousReserveRevenue_of_gt_top (by norm_num)]
  refine ⟨by norm_num, (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num),
    (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)⟩

-- A tail statement about the buyer laws is not a bound on every bid profile. At reserve `3`,
-- the all-`4` profile has two bids above the reserve, so its receipt exceeds `3`.
example : (3 : ℝ) < reserveReceipt 3 (fun _ : Fin 4 => (4 : ℝ)) := by
  let b : Fin 4 → ℝ := fun _ => 4
  have hs : 3 < secondHighestBid b :=
    (lt_secondHighestBid_iff (by norm_num)).2 ⟨0, 1, by decide, by norm_num [b], by norm_num [b]⟩
  change 3 < reserveReceipt 3 b
  have hh : 3 ≤ highestBid b := hs.le.trans (secondHighestBid_le_highestBid b)
  rw [reserveReceipt_eq_ite (by norm_num), ite_eq_left hh, max_eq_right hs.le]
  exact hs

/-! ## Axioms -/

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_anonymousReserveBenchmark_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinFour_anonymousReserveBenchmark_eq

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_anonymousReserveRevenue_lt_of_gt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinFour_anonymousReserveRevenue_lt_of_gt

/-- info: 'MathlibExt.GameTheory.MechanismDesign.SingleItemPricing.jinFour_anonymousReserveBenchmark_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jinFour_anonymousReserveBenchmark_mem

end MathlibExtTest.GameTheory.MechanismDesign.SingleItemLowerBounds.JinFourReserveBenchmark
