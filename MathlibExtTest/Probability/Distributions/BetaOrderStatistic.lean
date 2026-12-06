/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaOrderStatistic
import MathlibExt.Probability.Distributions.ExponentialRatio
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Tests for order statistics, the beta law and the order-statistic p-value

`orderStatisticPValue` is evaluated by unfolding it: on the sorted sample `(1/5, 1/4, 3/4)` the
second smallest value is `1/4` and the p-value is `binomTail 3 2 (1/4) = 5/32`, which differs from
the tail at the neighboring cutoff and at the neighboring order statistics; on the unsorted
sample `(3/4, 1/5, 1/4)` the smallest value is `1/5` and the p-value is
`binomTail 3 1 (1/5) = 61/125`. The beta distribution function `betaMeasure_nat_real_Iic` gives
`Beta(2, 2)((-∞, 1/4]) = 5/32`, and for `Beta(1, 3)` it agrees with the base formula
`1 - (1 - x)^3` of `betaMeasure_one_nat_Iic`. By `betaMeasure_nat_eq_withDensity`, `Beta(1, 1)`
gives `(0, 1/3]` the mass `1/3`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.Measurement

namespace MathlibExtTest.Probability.Distributions.BetaOrderStatistic

/-- **Sorted test sample.** The sample `(1/5, 1/4, 3/4)` of three P-values.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (several
P-values per gene, aggregated by an order statistic). -/
noncomputable def sortedSample : Fin 3 → ℝ := ![1 / 5, 1 / 4, 3 / 4]

/-- **Unsorted test sample.** The sample `(3/4, 1/5, 1/4)` of three P-values.

Source: Dittrich et al. (2008), *Identifying functional modules in protein–protein interaction
networks: an integrated exact approach*, Bioinformatics 24, i223–i231, Section 3.1.1 (several
P-values per gene, aggregated by an order statistic). -/
noncomputable def unsortedSample : Fin 3 → ℝ := ![3 / 4, 1 / 5, 1 / 4]

/-- The sorted sample is its own sorted rearrangement. -/
private theorem sort_sortedSample : Tuple.sort sortedSample = Equiv.refl _ := by
  rw [Tuple.sort_eq_refl_iff_monotone, Fin.monotone_iff_le_succ]
  intro i
  fin_cases i <;> norm_num [sortedSample]

/-- The second smallest value of the sorted sample is `1/4`. -/
private theorem orderStatistic_sortedSample_one : orderStatistic sortedSample 1 = 1 / 4 := by
  unfold orderStatistic
  rw [sort_sortedSample]
  norm_num [sortedSample]

/-- The smallest value of the unsorted sample is `1/5`, read off the sorted rearrangement. -/
private theorem orderStatistic_unsortedSample_zero : orderStatistic unsortedSample 0 = 1 / 5 := by
  unfold orderStatistic
  have hmono := Tuple.monotone_sort unsortedSample
  have hle : unsortedSample (Tuple.sort unsortedSample 0) ≤ 1 / 5 := by
    have h := hmono (Fin.zero_le ((Tuple.sort unsortedSample).symm 1))
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h
    simpa [unsortedSample] using h
  have hge : ∀ j, 1 / 5 ≤ unsortedSample j := by
    intro j
    fin_cases j <;> norm_num [unsortedSample]
  exact le_antisymm hle (hge _)

/-- `binomTail 3 2 (1/4) = 5/32`. -/
private theorem binomTail_three_two_quarter : binomTail 3 2 (1 / 4) = 5 / 32 := by
  rw [binomTail, show Finset.Icc 2 3 = {2, 3} from by decide]
  norm_num [Nat.choose]

/-- **Order-statistic p-value of a sorted sample.** Unfolding the definition, the p-value at the
second smallest value `1/4` of `(1/5, 1/4, 3/4)` is `binomTail 3 2 (1/4) = 5/32`. -/
example : orderStatisticPValue sortedSample 1 = 5 / 32 := by
  unfold orderStatisticPValue
  rw [orderStatistic_sortedSample_one]
  exact binomTail_three_two_quarter

/-- **The cutoff is the rank plus one.** The p-value `5/32` at index `1` differs from the tail
`binomTail 3 1 (1/4) = 37/64` at the cutoff `1`. -/
example : orderStatisticPValue sortedSample 1 ≠ binomTail 3 1 (1 / 4) := by
  unfold orderStatisticPValue
  rw [orderStatistic_sortedSample_one]
  change binomTail 3 2 (1 / 4) ≠ _
  rw [binomTail_three_two_quarter, binomTail, show Finset.Icc 1 3 = {1, 2, 3} from by decide]
  norm_num [Nat.choose]

/-- **The p-value reads the order statistic, not a neighbor.** At index `1` the p-value `5/32`
differs from the tail at the smallest value `1/5`, `binomTail 3 2 (1/5) = 13/125`, and at the
largest value `3/4`, `binomTail 3 2 (3/4) = 27/32`. -/
example : orderStatisticPValue sortedSample 1 ≠ binomTail 3 2 (1 / 5) ∧
    orderStatisticPValue sortedSample 1 ≠ binomTail 3 2 (3 / 4) := by
  unfold orderStatisticPValue
  rw [orderStatistic_sortedSample_one]
  change binomTail 3 2 (1 / 4) ≠ _ ∧ binomTail 3 2 (1 / 4) ≠ _
  rw [binomTail_three_two_quarter]
  simp only [binomTail, show Finset.Icc 2 3 = {2, 3} from by decide]
  norm_num [Nat.choose]

/-- **Order-statistic p-value of an unsorted sample.** The smallest value of `(3/4, 1/5, 1/4)` is
`1/5`, and the p-value at index `0` is `binomTail 3 1 (1/5) = 1 - (4/5)^3 = 61/125`. -/
example : orderStatisticPValue unsortedSample 0 = 61 / 125 := by
  unfold orderStatisticPValue
  rw [orderStatistic_unsortedSample_zero, binomTail,
    show Finset.Icc ((0 : Fin 3) + 1 : ℕ) 3 = {1, 2, 3} from by decide]
  norm_num [Nat.choose]

/-- **Beta(2, 2) distribution function.** `Beta(2, 2)((-∞, 1/4]) = binomTail 3 2 (1/4) = 5/32`. -/
example : (betaMeasure ((1 : ℕ) + 1) ((1 : ℕ) + 1)).real (Set.Iic (1 / 4)) = 5 / 32 := by
  rw [betaMeasure_nat_real_Iic 1 1 ⟨by norm_num, by norm_num⟩]
  exact binomTail_three_two_quarter

/-- **Agreement with the base `Beta(1, i)` formula.** For `Beta(1, 3)` the binomial tail
`binomTail 3 1 x` equals `1 - (1 - x)^3`, the distribution function of
`betaMeasure_one_nat_Iic`, at `x = 1/3`. -/
example : (betaMeasure ((0 : ℕ) + 1) ((2 : ℕ) + 1)).real (Set.Iic (1 / 3)) =
    (betaMeasure 1 ((3 : ℕ) : ℝ)).real (Set.Iic (1 / 3)) := by
  rw [betaMeasure_nat_real_Iic 0 2 ⟨by norm_num, by norm_num⟩,
    betaMeasure_one_nat_Iic (by norm_num) ⟨by norm_num, by norm_num⟩, binomTail,
    show Finset.Icc (0 + 1) (0 + 2 + 1) = {1, 2, 3} from by decide]
  norm_num [Nat.choose]

/-- **Beta(1, 1) is uniform on `(0, 1]`.** By `betaMeasure_nat_eq_withDensity` with `a = b = 0`,
`Beta(1, 1)((0, 1/3]) = 1/3`. -/
example : betaMeasure ((0 : ℕ) + 1) ((0 : ℕ) + 1) (Set.Ioc 0 (1 / 3)) =
    ENNReal.ofReal (1 / 3) := by
  rw [betaMeasure_nat_eq_withDensity, withDensity_apply _ measurableSet_Ioc,
    Measure.restrict_restrict measurableSet_Ioc, Set.Ioc_inter_Ioc]
  norm_num [Real.volume_Ioc]

end MathlibExtTest.Probability.Distributions.BetaOrderStatistic
