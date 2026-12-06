/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.NestedMixtureLRT

/-!
# Tests for likelihood-ratio tests between nested finite mixtures

* `mixtureLik` with unequal proportions `1/4, 3/4` and component likelihoods `θ x`: the value `5`
  at `x = 1`, not the equal-weight value `4` and not the swapped-weight value `3`.
* `mixtureLogLik` of two observations is the sum `log 5 + log 10`, not `log (5 + 10)`.
* `lrtStatistic` is `2 (ℓ₁ - ℓ₀)`, with the sign of the alternative minus the null.
* `ChiSquareLRTRejects` unfolds with its degrees of freedom, rejects at `5%` with two degrees of
  freedom for `2Δℓ = 10` and does not reject for `2Δℓ = 4`.
* `classMedian` unfolds to the quantile of level `(2k + 1)/(2K)` for several `K` and `k`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Real
open MathlibExt.Probability.Statistics.NestedMixtureLRT

namespace MathlibExtTest.Probability.Statistics.NestedMixtureLRT

/-- The component likelihood `f(θ, x) = θ x`. -/
def lin (θ x : ℝ) : ℝ := θ * x

/-- A two-class mixture with proportions `1/4, 3/4` and parameters `2, 6` gives `5` at `x = 1`. -/
example : mixtureLik ![1 / 4, 3 / 4] lin ![2, 6] 1 = 5 := by
  simp [mixtureLik, lin, Fin.sum_univ_two]
  norm_num

/-- The proportions are not ignored: the equal-weight value would be `4`. -/
example : mixtureLik ![1 / 4, 3 / 4] lin ![2, 6] 1 ≠ 4 := by
  simp [mixtureLik, lin, Fin.sum_univ_two]
  norm_num

/-- Proportions are matched to their own classes: the swapped value would be `3`. -/
example : mixtureLik ![1 / 4, 3 / 4] lin ![2, 6] 1 ≠ 3 := by
  simp [mixtureLik, lin, Fin.sum_univ_two]
  norm_num

/-- The log-likelihood of the observations `1, 2` is `log 5 + log 10`. -/
lemma logLik_one_two : mixtureLogLik ![1 / 4, 3 / 4] lin ![2, 6] ![1, 2] = log 5 + log 10 := by
  simp [mixtureLogLik, mixtureLik, lin, Fin.sum_univ_two]
  norm_num

/-- The log-likelihood is a sum of logarithms, not the logarithm of the summed likelihoods. -/
example : mixtureLogLik ![1 / 4, 3 / 4] lin ![2, 6] ![1, 2] ≠ log 15 := by
  rw [logLik_one_two, ← log_mul (by norm_num) (by norm_num)]
  intro h
  have := log_injOn_pos (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 5 * 10))
    (Set.mem_Ioi.2 (by norm_num : (0 : ℝ) < 15)) h
  norm_num at this

/-- A class with proportion `0` and any parameter is invisible. -/
example (x : ℝ) :
    mixtureLik ![1 / 4, 3 / 4, 0] lin ![2, 6, 100] x =
      mixtureLik ![1 / 4, 3 / 4] lin ![2, 6] x := by
  simp [mixtureLik, lin, Fin.sum_univ_three, Fin.sum_univ_two]

/-- The likelihood-ratio statistic of `ℓ₀ = -3` and `ℓ₁ = -1` is `4`. -/
example : lrtStatistic (-3) (-1) = 4 := by
  norm_num [lrtStatistic]

/-- The statistic is alternative minus null: swapping the arguments gives `-4`. -/
example : lrtStatistic (-1) (-3) = -4 := by
  norm_num [lrtStatistic]

/-- The test compares `2Δℓ` with the critical value of its own degrees of freedom. -/
example (α ℓ₀ ℓ₁ : ℝ) :
    ChiSquareLRTRejects 3 α ℓ₀ ℓ₁ ↔ chiSquareCriticalValue 3 α < 2 * (ℓ₁ - ℓ₀) := Iff.rfl

/-- With two degrees of freedom, `2Δℓ = 10` is significant at `5%`. -/
example : ChiSquareLRTRejects 2 (5 / 100) (-5) 0 := by
  rw [ChiSquareLRTRejects, lrtStatistic]
  linarith [chiSquareCriticalValue_two_five_percent.2]

/-- With two degrees of freedom, `2Δℓ = 4` is not significant at `5%`. -/
example : ¬ ChiSquareLRTRejects 2 (5 / 100) (-2) 0 := by
  rw [ChiSquareLRTRejects, lrtStatistic]
  linarith [chiSquareCriticalValue_two_five_percent.1]

/-- With two degrees of freedom, `2Δℓ = 8` is significant at `5%` but not at `1%`. -/
example : ChiSquareLRTRejects 2 (5 / 100) (-4) 0 ∧ ¬ ChiSquareLRTRejects 2 (1 / 100) (-4) 0 := by
  rw [ChiSquareLRTRejects, ChiSquareLRTRejects, lrtStatistic]
  constructor
  · linarith [chiSquareCriticalValue_two_five_percent.2]
  · linarith [chiSquareCriticalValue_two_one_percent.1]

/-- The second of four classes is represented by the quantile of level `3/8`. -/
example (μ : Measure ℝ) : classMedian μ 4 1 = cdfQuantile μ (3 / 8) := by
  simp [classMedian]
  norm_num

/-- The last of three classes is represented by the quantile of level `5/6`. -/
example (μ : Measure ℝ) : classMedian μ 3 2 = cdfQuantile μ (5 / 6) := by
  simp [classMedian]
  norm_num

/-- With one class the representative is the median, the quantile of level `1/2`. -/
example (μ : Measure ℝ) : classMedian μ 1 0 = cdfQuantile μ (1 / 2) := by
  simp [classMedian]

/-- Beta class medians lie in `[0, 1]`. -/
example : classMedian (betaMeasure 2 3) 10 9 ∈ Icc (0 : ℝ) 1 :=
  classMedian_betaMeasure_mem_Icc (by norm_num) (by norm_num) 9

end MathlibExtTest.Probability.Statistics.NestedMixtureLRT
