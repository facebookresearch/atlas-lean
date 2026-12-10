/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.PairedABTest

/-!
# Tests for the always-valid paired A/B test

The confidence set at time `0` is the whole line; rejection is `|S n|` exceeding the radius; the
interval form at time `1`; the bounded-observation corollaries at a random time; the e-process
starts at `1`; and every axiom report is pinned.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.PairedABTest

open MathlibExt.Probability.Statistics

/-- At time `0` the confidence set is the whole line when `t > 0` and `0 < α ≤ 2`. -/
example {Ω : Type*} (c : ℝ≥0) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (hα2 : α ≤ 2)
    (A B : ℕ → Ω → ℝ) (ω : Ω) : pairedContrastConfSeq c t α A B 0 ω = Set.univ := by
  ext θ
  simp only [pairedContrastConfSeq, Finset.range_zero, Finset.sum_empty, Nat.cast_zero,
    zero_mul, sub_zero, abs_zero, mul_zero, zero_div, zero_add, Set.mem_ofPred_eq,
    Set.mem_univ, iff_true]
  exact div_nonneg (log_nonneg (by rw [le_div_iff₀ hα]; linarith)) ht.le

/-- The test rejects exactly when `|S n|` exceeds the radius `t c n / 2 + log (2 / α) / t`. -/
example {Ω : Type*} (c : ℝ≥0) (t α : ℝ) (A B : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    (0 : ℝ) ∉ pairedContrastConfSeq c t α A B n ω ↔
      t * c * n / 2 + log (2 / α) / t < |∑ i ∈ Finset.range n, (A (i + 1) ω - B (i + 1) ω)| := by
  simp [pairedContrastConfSeq]

/-- At time `1` the confidence set is the interval around the first contrast. -/
example {Ω : Type*} (c : ℝ≥0) {t : ℝ} (ht : 0 < t) (α : ℝ) (A B : ℕ → Ω → ℝ) (ω : Ω) :
    pairedContrastConfSeq c t α A B 1 ω =
      Set.Icc (A 1 ω - B 1 ω - (t * c / 2 + log (2 / α) / t))
        (A 1 ω - B 1 ω + (t * c / 2 + log (2 / α) / t)) := by
  rw [pairedContrastConfSeq_eq_Icc c ht α A B le_rfl ω]
  simp

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {A B : ℕ → Ω → ℝ}

/-- Observations in `[0, 1]` with equal conditional means: the test stopped at any random time
rejects with probability at most `α`. -/
example (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] 0)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (T : Ω → ℕ) :
    μ.real {ω | (0 : ℝ) ∉ pairedContrastConfSeq 1 t α A B (T ω) ω} ≤ α := by
  refine le_trans (measureReal_mono ?_) (pairedABTest_typeI_of_mem_Icc hA hB hA01 hB01 hmean ht hα)
  intro ω hω
  exact ⟨T ω, hω⟩

/-- Observations in `[0, 1]` with conditional mean contrast `Δ`: coverage at any random time. -/
example (hA : StronglyAdapted ℱ A) (hB : StronglyAdapted ℱ B)
    (hA01 : ∀ i, ∀ᵐ ω ∂μ, A (i + 1) ω ∈ Set.Icc (0 : ℝ) 1)
    (hB01 : ∀ i, ∀ᵐ ω ∂μ, B (i + 1) ω ∈ Set.Icc (0 : ℝ) 1) {Δ : ℝ}
    (hmean : ∀ i, μ[fun ω ↦ A (i + 1) ω - B (i + 1) ω | ℱ i] =ᵐ[μ] fun _ ↦ Δ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) (T : Ω → ℕ) :
    1 - α ≤ μ.real {ω | Δ ∈ pairedContrastConfSeq 1 t α A B (T ω) ω} :=
  pairedContrastConfSeq_coverage_at hA hB
    (hasCondSubgaussianMGF_pairedContrast_of_mem_Icc hA hB hA01 hB01 hmean) ht hα T

/-- The paired-contrast e-process starts at `1`. -/
example (c : ℝ≥0) (t : ℝ) (ω : Ω) : pairedContrastEProcess c t A B 0 ω = 1 := by
  simp [pairedContrastEProcess]

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_eq_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_eq_Icc

/-- info: 'MathlibExt.Probability.Statistics.measureReal_exists_not_mem_pairedContrastConfSeq_le'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_exists_not_mem_pairedContrastConfSeq_le

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_coverage' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_coverage

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_coverage_at' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_coverage_at

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_typeI' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_typeI

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_typeI_at' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_typeI_at

/-- info: 'MathlibExt.Probability.Statistics.hasCondSubgaussianMGF_pairedContrast_of_mem_Icc'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasCondSubgaussianMGF_pairedContrast_of_mem_Icc

/-- info: 'MathlibExt.Probability.Statistics.pairedContrastConfSeq_coverage_of_mem_Icc' depends
on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedContrastConfSeq_coverage_of_mem_Icc

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_typeI_of_mem_Icc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_typeI_of_mem_Icc

/-- info: 'MathlibExt.Probability.Statistics.isTestSupermartingale_pairedContrastEProcess'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms isTestSupermartingale_pairedContrastEProcess

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_isValidPValue_at' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_isValidPValue_at

/-- info: 'MathlibExt.Probability.Statistics.pairedABTest_oneSided_typeI' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pairedABTest_oneSided_typeI

end MathlibExtTest.PairedABTest
