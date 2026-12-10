/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.PairedABTest
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Independence.InfinitePi

/-!
# Tests for the always-valid paired A/B test

The confidence set at time `0` is the whole line; rejection is `|S n|` exceeding the radius; the
interval form at time `1`; the bounded-observation corollaries at a random time; a concrete
model with fluctuating contrasts (independent rounds, each a pair with a common law on the unit
square, the two observations of a pair possibly dependent) satisfies the hypotheses of the
bounded coverage theorem; the e-process starts at `1`; and every axiom report is pinned.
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

/-- A concrete model with fluctuating contrasts: the rounds are independent, and round `i` is a
pair `ω i = (A i, B i)` with a common law `ν` on the unit square, under which the two
observations of a pair may be dependent. With the natural filtration of the rounds, coverage of
the mean contrast `∫ (x.1 - x.2) dν` holds at every time simultaneously. -/
example (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
    (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) {t α : ℝ} (ht : 0 < t)
    (hα : 0 < α) :
    1 - α ≤ (Measure.infinitePi fun _ : ℕ ↦ ν).real
      {ω | ∀ n, (∫ x, (x.1 - x.2) ∂ν) ∈
        pairedContrastConfSeq 1 t α (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) n ω} := by
  set μ := Measure.infinitePi fun _ : ℕ ↦ ν with hμ
  have hcoord : ∀ i, StronglyMeasurable (fun ω : ℕ → ℝ × ℝ ↦ ω i) :=
    fun i ↦ (measurable_pi_apply i).stronglyMeasurable
  have hadp : StronglyAdapted (Filtration.natural (fun i (ω : ℕ → ℝ × ℝ) ↦ ω i) hcoord)
      (fun i (ω : ℕ → ℝ × ℝ) ↦ ω i) :=
    Filtration.stronglyAdapted_natural hcoord
  have hindep : iIndepFun (fun i (ω : ℕ → ℝ × ℝ) ↦ ω i) μ :=
    iIndepFun_infinitePi (P := fun _ ↦ ν) (X := fun _ x ↦ x) (fun _ ↦ measurable_id)
  have hmap : ∀ j, μ.map (fun ω ↦ ω j) = ν := fun j ↦ Measure.infinitePi_map_eval _ j
  have hsq : ∀ j, ∀ᵐ ω ∂μ, ω j ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro j
    have h : ∀ᵐ y ∂(μ.map fun ω ↦ ω j), y ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
      rw [hmap j]
      exact hν
    exact ae_of_ae_map (measurable_pi_apply j).aemeasurable h
  refine pairedContrastConfSeq_coverage_of_mem_Icc
    (ℱ := Filtration.natural (fun i (ω : ℕ → ℝ × ℝ) ↦ ω i) hcoord)
    (fun i ↦ (hadp i).fst) (fun i ↦ (hadp i).snd) ?_ ?_ ?_ ht hα
  · intro i
    filter_upwards [hsq (i + 1)] with ω hω
    exact hω.1
  · intro i
    filter_upwards [hsq (i + 1)] with ω hω
    exact hω.2
  · intro i
    have hind := hindep.indep_comap_natural_of_lt hcoord (Nat.lt_succ_self i)
    have hf : StronglyMeasurable[MeasurableSpace.comap (fun ω : ℕ → ℝ × ℝ ↦ ω (i + 1))
        inferInstance] (fun ω : ℕ → ℝ × ℝ ↦ (ω (i + 1)).1 - (ω (i + 1)).2) :=
      ((continuous_fst.sub continuous_snd).measurable.comp
        (comap_measurable (fun ω : ℕ → ℝ × ℝ ↦ ω (i + 1)))).stronglyMeasurable
    have hint : ∫ ω, ((ω (i + 1)).1 - (ω (i + 1)).2) ∂μ = ∫ x, (x.1 - x.2) ∂ν := by
      rw [← hmap (i + 1), integral_map (measurable_pi_apply (i + 1)).aemeasurable
        (continuous_fst.sub continuous_snd).aestronglyMeasurable]
    refine (condExp_indep_eq (measurable_pi_apply (i + 1)).comap_le
      (Filtration.le _ i) hf hind).trans ?_
    exact Filter.Eventually.of_forall fun _ ↦ hint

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
