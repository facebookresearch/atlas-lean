/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ExactTwoSidedSignTest

/-!
# Tests for the exact two-sided sign test

The binomial-law conclusion and the distance-tail probabilities are checked for four
independent measurable differences on a probability space with a common atomless
probability law and a population median.
The observed counts one, zero, and two exercise a proper tail, an extreme tail, and the
central event in
`WantedExt.Probability.ExactTwoSidedSignTestWanted.hasLaw_positiveCount_and_twoSidedPValue`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.PoissonWeakConvergence (binomialProbMeasure)
open WantedExt.Probability.ExactTwoSidedSignTestWanted

namespace MathlibExtTest.Probability.ExactTwoSidedSignTest

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Fin 4 → Ω → ℝ) (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    HasLaw (fun ω => (positiveCount (fun i => D i ω) m₀ : ℝ))
      (binomialProbMeasure 4 ⟨1 / 2, by norm_num⟩ : Measure ℝ) μ ∧
    μ.real {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - 4| ≥ 2} = 5 / 8 ∧
    twoSidedPValue 4 1 = 5 / 8 := by
  have h := hasLaw_positiveCount_and_twoSidedPValue μ (by norm_num) D hMeas hIndep
    ν hLaw m₀ hMedian
  have h₁ := h.2 1 (by norm_num)
  norm_num [Finset.sum_filter, Finset.sum_range_succ, Nat.choose] at h₁
  exact ⟨h.1, h₁.1.trans h₁.2, h₁.2⟩

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Fin 4 → Ω → ℝ) (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    μ.real {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - 4| ≥ 4} = 1 / 8 ∧
    twoSidedPValue 4 0 = 1 / 8 := by
  have h := (hasLaw_positiveCount_and_twoSidedPValue μ (by norm_num) D hMeas hIndep
    ν hLaw m₀ hMedian).2 0 (by norm_num)
  norm_num [Finset.sum_filter, Finset.sum_range_succ, Nat.choose] at h
  exact ⟨h.1.trans h.2, h.2⟩

example {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (D : Fin 4 → Ω → ℝ) (hMeas : ∀ i, Measurable (D i)) (hIndep : iIndepFun D μ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] [NoAtoms ν]
    (hLaw : ∀ i, HasLaw (D i) ν μ) (m₀ : ℝ) (hMedian : IsMedian ν m₀) :
    μ.real {ω | |2 * (positiveCount (fun i => D i ω) m₀ : ℝ) - 4| ≥ 0} = 1 ∧
    twoSidedPValue 4 2 = 1 := by
  have h := (hasLaw_positiveCount_and_twoSidedPValue μ (by norm_num) D hMeas hIndep
    ν hLaw m₀ hMedian).2 2 (by norm_num)
  norm_num [Finset.sum_filter, Finset.sum_range_succ, Nat.choose] at h
  exact ⟨by simp, h.2⟩

end MathlibExtTest.Probability.ExactTwoSidedSignTest
