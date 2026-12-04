/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.Distributions.TopOrderStatistics
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-! # Checks for the largest and second-largest values

A tie for the top counts twice; a single value has no second; at an atom the strict and the
ordinary distribution functions of the largest value differ; a negative threshold breaks the
product formula for the clamped second value; the second-order bound applies to
arbitrary, nonidentical marginal values; and the product formulas need independence.
-/

open MeasureTheory
open MathlibExt.Probability.OrderStatistics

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

-- At an atom the strict and the ordinary distribution functions of the largest value differ:
-- `P(highestBid < 3) = 0` above, but `P(highestBid ≤ 3) = 1`.
example : Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ)) {b | highestBid b ≤ 3} = 1 := by
  refine le_antisymm prob_le_one ?_
  calc (1 : ENNReal) = Measure.pi (fun _ : Fin 2 => Measure.dirac (3 : ℝ))
        (Set.univ.pi fun _ => Set.Iic 3) := by
          rw [Measure.pi_pi]; simp [Measure.dirac_apply' _ measurableSet_Iic]
    _ ≤ _ := measure_mono fun b hb => by
          by_contra h
          obtain ⟨i, hi⟩ := (lt_highestBid_iff (by norm_num)).1 (not_le.1 h)
          exact absurd (hb i (Set.mem_univ i)) (not_le.2 hi)

/-- Two values equal to the same fair bit: a joint law that is not a product. -/
noncomputable def sameBit : Measure (Fin 2 → ℝ) :=
  (1 / 2 : ENNReal) • Measure.dirac (fun _ => 0) + (1 / 2 : ENNReal) • Measure.dirac (fun _ => 1)

-- Each value is below `1/2` with probability `1/2`, so the independent formula would give `1/4`
-- for the largest value; under `sameBit` the probability is `1/2`.
example (i : Fin 2) : sameBit {b | b i < 1 / 2} = 1 / 2 := by
  have hm : MeasurableSet {b : Fin 2 → ℝ | b i < 1 / 2} :=
    measurableSet_lt (measurable_pi_apply i) measurable_const
  simp only [sameBit, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hm]
  norm_num [Set.indicator]

example : sameBit {b | highestBid b < 1 / 2} = 1 / 2 := by
  have hm : MeasurableSet {b : Fin 2 → ℝ | highestBid b < 1 / 2} :=
    measurableSet_lt measurable_highestBid measurable_const
  have h0 : highestBid (fun _ : Fin 2 => (0 : ℝ)) < 1 / 2 := by
    by_contra h
    obtain ⟨i, hi⟩ := (le_highestBid_iff (by norm_num)).1 (not_lt.1 h)
    norm_num at hi
  have h1 : ¬ highestBid (fun _ : Fin 2 => (1 : ℝ)) < 1 / 2 :=
    not_lt.2 ((le_highestBid_iff (by norm_num)).2 ⟨0, by norm_num⟩)
  simp only [sameBit, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, Measure.dirac_apply' _ hm,
    Set.indicator, Set.mem_ofPred_eq, h0, h1, ite_true, ite_false]
  norm_num

-- Negative threshold control: for two values equal to `-2`, both marginal distribution
-- functions are `1` at `t = -1`, so the independent formula gives `1`; but the clamped
-- second-largest value is `0`, so `P(secondHighestBid ≤ -1) = 0`. The product formula
-- `pi_secondHighestBid_le` and its interpretations need `t ≥ 0`.
example : Measure.pi (fun _ : Fin 2 => Measure.dirac (-2 : ℝ)) {b | secondHighestBid b ≤ -1} = 0 ∧
    (∏ _i : Fin 2, Measure.dirac (-2 : ℝ) (Set.Iic (-1))) +
      ∑ i : Fin 2, Measure.dirac (-2 : ℝ) (Set.Ioi (-1)) *
        ∏ _j ∈ Finset.univ.erase i, Measure.dirac (-2 : ℝ) (Set.Iic (-1)) = 1 := by
  constructor
  · exact measure_mono_null (fun b (hb : secondHighestBid b ≤ -1) =>
      absurd hb (not_le.2 (by linarith [secondHighestBid_nonneg b]))) measure_empty
  · norm_num [Measure.dirac_apply' _ measurableSet_Iic, Measure.dirac_apply' _ measurableSet_Ioi,
      Set.indicator]

-- The second-order bound with three different marginal values.
example : (1 / 2 : ℝ) * (1 - Real.log (1 / 2)) ≤
    (∏ i, (![3 / 4, 4 / 5, 1] : Fin 3 → ℝ) i) +
      ∑ i, (1 - (![3 / 4, 4 / 5, 1] : Fin 3 → ℝ) i) *
        ∏ j ∈ Finset.univ.erase i, (![3 / 4, 4 / 5, 1] : Fin 3 → ℝ) j :=
  le_prod_add_sum_of_le_prod _ (fun i => by fin_cases i <;> norm_num)
    (fun i => by fin_cases i <;> norm_num) (by norm_num)
    (by simp [Fin.prod_univ_three]; norm_num)
