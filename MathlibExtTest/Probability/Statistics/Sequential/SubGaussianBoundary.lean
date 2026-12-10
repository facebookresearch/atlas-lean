/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Sequential.SubGaussianBoundary
public import MathlibExt.Probability.AzumaInequality
public import MathlibExtTest.Probability.Statistics.Sequential.PairedModel

/-!
# Tests for time-uniform boundaries with conditionally sub-Gaussian increments

Bounded martingale differences satisfy the hypotheses (through the conditional Hoeffding lemma
`ProbabilityTheory.hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero`), so the one-sided and
two-sided boundaries apply to them. The `1`-sub-Gaussian form over times `n ≥ 1` follows from the
general statement, the zero process gives a non-vacuity check of the supermartingale, and every
axiom report is pinned. Each of the four theorems is also applied to a concrete process: the
centred contrasts of the paired model of `MathlibExtTest.PairedModel`, with independent rounds
drawn from a law on the unit square.
-/

@[expose] public section

open MeasureTheory Real ProbabilityTheory
open scoped NNReal

namespace MathlibExtTest.SubGaussianBoundary

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} [StandardBorelSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {X : ℕ → Ω → ℝ}

/-- Bounded martingale differences: increments in `[a, b]` with conditional mean `0` satisfy the
hypotheses with variance proxy `((b - a) / 2) ^ 2`, so the one-sided boundary holds. -/
example (hX : StronglyAdapted ℱ X) {a b : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, X (i + 1) ω ∈ Set.Icc a b)
    (hc : ∀ i, μ[X (i + 1) | ℱ i] =ᵐ[μ] 0) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * n / 2 + log (1 / α) / t
      ≤ ∑ i ∈ Finset.range n, X (i + 1) ω} ≤ α :=
  measureReal_exists_le_sum_of_hasCondSubgaussianMGF hX
    (fun i ↦ hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i)
      ((hX (i + 1)).mono (ℱ.le (i + 1))).measurable.aemeasurable (hb i) (hc i)) ht hα

/-- The same bounded increments give the two-sided boundary with `log (2 / α)`. -/
example (hX : StronglyAdapted ℱ X) {a b : ℝ}
    (hb : ∀ i, ∀ᵐ ω ∂μ, X (i + 1) ω ∈ Set.Icc a b)
    (hc : ∀ i, μ[X (i + 1) | ℱ i] =ᵐ[μ] 0) {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, t * ((‖b - a‖₊ / 2) ^ 2 : ℝ≥0) * n / 2 + log (2 / α) / t
      ≤ |∑ i ∈ Finset.range n, X (i + 1) ω|} ≤ α :=
  measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF hX
    (fun i ↦ hasCondSubgaussianMGF_of_mem_Icc_of_condExp_eq_zero (ℱ.le i)
      ((hX (i + 1)).mono (ℱ.le (i + 1))).measurable.aemeasurable (hb i) (hc i)) ht hα

/-- The `1`-sub-Gaussian form over times `n ≥ 1`:
`P(∃ n ≥ 1, S n ≥ t n / 2 + log (1 / α) / t) ≤ α`. -/
example (hX : StronglyAdapted ℱ X)
    (hsubG : ∀ i, HasCondSubgaussianMGF (ℱ i) (ℱ.le i) (X (i + 1)) 1 μ)
    {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    μ.real {ω | ∃ n : ℕ, 1 ≤ n ∧
      t * n / 2 + log (1 / α) / t ≤ ∑ i ∈ Finset.range n, X (i + 1) ω} ≤ α := by
  refine le_trans (measureReal_mono ?_)
    (measureReal_exists_le_sum_of_hasCondSubgaussianMGF hX hsubG ht hα)
  rintro ω ⟨n, -, hn⟩
  exact ⟨n, by simpa using hn⟩

/-- Non-vacuity of the supermartingale: the zero process is conditionally sub-Gaussian with
variance proxy `0`, and its exponential process is the constant `1`. -/
example (t : ℝ) :
    Supermartingale (fun n (_ : Ω) ↦ exp (t * ∑ _i ∈ Finset.range n, (0 : ℝ)
      - ((0 : ℝ≥0) : ℝ) * t ^ 2 * n / 2)) ℱ μ :=
  supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF (X := fun _ _ ↦ (0 : ℝ)) (c := 0)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ HasCondSubgaussianMGF.fun_zero) t

section ConcreteModel

open MathlibExtTest.PairedModel

variable (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν]
  (hν : ∀ᵐ x ∂ν, x ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
include hν

/-- Concrete instance: in the paired model the sum of the first `n` centred contrasts is
sub-Gaussian with parameter `n`, which gives Hoeffding's fixed-time tail bound. -/
example (n : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real
      {ω | ε ≤ ∑ i ∈ Finset.range n, ((ω (i + 1)).1 - (ω (i + 1)).2 - ∫ x, (x.1 - x.2) ∂ν)}
      ≤ exp (-ε ^ 2 / (2 * n)) := by
  have h := (hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF
    (stronglyAdapted_centred ν) (hasCondSubgaussianMGF_centred ν hν) n).measure_ge_le hε
  simpa using h

/-- Concrete instance: in the paired model, `exp (t S n - t² n / 2)` built from the centred
contrasts is a supermartingale for the natural filtration of the rounds. -/
example (t : ℝ) :
    Supermartingale (fun n (ω : ℕ → ℝ × ℝ) ↦ exp (t * ∑ i ∈ Finset.range n,
        ((ω (i + 1)).1 - (ω (i + 1)).2 - ∫ x, (x.1 - x.2) ∂ν) - ((1 : ℝ≥0) : ℝ) * t ^ 2 * n / 2))
      roundsFiltration (Measure.infinitePi fun _ : ℕ ↦ ν) :=
  supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF (stronglyAdapted_centred ν)
    (hasCondSubgaussianMGF_centred ν hν) t

/-- Concrete instance: in the paired model the centred contrast sum ever reaches the line
`t n / 2 + log (1 / α) / t` with probability at most `α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω | ∃ n : ℕ, t * n / 2 + log (1 / α) / t
      ≤ ∑ i ∈ Finset.range n, ((ω (i + 1)).1 - (ω (i + 1)).2 - ∫ x, (x.1 - x.2) ∂ν)} ≤ α := by
  simpa only [NNReal.coe_one, mul_one] using
    measureReal_exists_le_sum_of_hasCondSubgaussianMGF (stronglyAdapted_centred ν)
      (hasCondSubgaussianMGF_centred ν hν) ht hα

/-- Concrete instance: in the paired model the absolute centred contrast sum ever reaches the
line `t n / 2 + log (2 / α) / t` with probability at most `α`. -/
example {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    (Measure.infinitePi fun _ : ℕ ↦ ν).real {ω | ∃ n : ℕ, t * n / 2 + log (2 / α) / t
      ≤ |∑ i ∈ Finset.range n, ((ω (i + 1)).1 - (ω (i + 1)).2 - ∫ x, (x.1 - x.2) ∂ν)|} ≤ α := by
  simpa only [NNReal.coe_one, mul_one] using
    measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF (stronglyAdapted_centred ν)
      (hasCondSubgaussianMGF_centred ν hν) ht hα

end ConcreteModel

/-- info: 'ProbabilityTheory.hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hasSubgaussianMGF_sum_range_add_one_of_hasCondSubgaussianMGF

/-- info: 'ProbabilityTheory.supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms supermartingale_exp_mul_sum_sub_of_hasCondSubgaussianMGF

/-- info: 'ProbabilityTheory.measureReal_exists_le_sum_of_hasCondSubgaussianMGF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_exists_le_sum_of_hasCondSubgaussianMGF

/-- info: 'ProbabilityTheory.measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF' depends on
axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms measureReal_exists_le_abs_sum_of_hasCondSubgaussianMGF

end MathlibExtTest.SubGaussianBoundary
