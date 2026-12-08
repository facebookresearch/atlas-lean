/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.MechanismDesign.SharpAnonymousPricing.Statement
public import MathlibExt.GameTheory.MechanismDesign.TriangularFrontierSubset

@[expose] public section

/-! # Bridges from the `Statement` vocabulary to the canonical benchmarks

`apRevenueAt` is the integral of the actual anonymous receipt; a real bound on it is the
canonical `ℝ≥0∞` benchmark bound when the bound is nonnegative. A candidate with jointly measurable
allocations that is BIC and interim IR in the `SharpAnonymousPricing` model is canonically
Bayesian admissible, so its
revenue lies in the canonical optimum set. Nothing here relates the two revenue curves at `q = 0`
or the benchmarks when anonymous pricing is unbounded.
-/

open MeasureTheory Set Filter Topology Function
open scoped ENNReal

namespace SharpOptCrosswalk

open MathlibExt.GameTheory.MechanismDesign
open SharpAnonymousPricing (leftCDF IsValueLaw apRevenueAt Mechanism)
open SingleItemPricing (anonymousReceipt anonymousPricingBenchmark acceptProb)

/-- For independent probability laws `μ` and any price `p`, `apRevenueAt μ p` equals the
expected anonymous receipt `∫ v, anonymousReceipt p v ∂Measure.pi μ`. -/
theorem apRevenueAt_eq_integral {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (p : ℝ) : apRevenueAt μ p = ∫ v, anonymousReceipt p v ∂Measure.pi μ := by
  rw [SingleItemPricing.expectedAnonymousRevenue_eq]
  rfl

/-! ## Row 3: real upper bounds versus the `ℝ≥0∞` benchmark (bridge needs `0 ≤ A`) -/

theorem forall_apRevenueAt_le_iff {n : ℕ} (μ : Fin n → Measure ℝ)
    [∀ i, IsProbabilityMeasure (μ i)] {A : ℝ} (hA : 0 ≤ A) :
    (∀ p, 0 ≤ p → apRevenueAt μ p ≤ A) ↔ anonymousPricingBenchmark μ ≤ ENNReal.ofReal A := by
  rw [SingleItemPricing.anonymousPricingBenchmark_le_iff]
  refine forall₂_congr fun p _ => ?_
  rw [apRevenueAt_eq_integral, ENNReal.ofReal_le_ofReal_iff hA]

/-- Any `SharpAnonymousPricing.Mechanism` satisfying `M.IsBayesOptimalCandidate μ` with
measurable allocations is canonically `SingleItemPricing.IsBayesianAdmissible`. -/
theorem isBayesianAdmissible_of_candidate {n : ℕ} (μ : Fin n → Measure ℝ) (M : Mechanism n)
    (hM : M.IsBayesOptimalCandidate μ) (hm : ∀ i, Measurable fun v => M.alloc v i) :
    SingleItemPricing.IsBayesianAdmissible μ M.alloc M.pay :=
  let ⟨⟨hn, hf, _, hs, hx⟩, hb, hi⟩ := hM
  ⟨hm, hn, hf, hx, fun i t _ => hs i t, fun i => (hb i).mono fun _ ht s _ => ht s, hi⟩

/-- For independent laws `μ` supported on `[0, ∞)` and a measurable `M.IsBayesOptimalCandidate
μ`, `M.revenue μ` belongs to `optimalSupportRevenueSet μ`. -/
theorem revenue_mem_optimalSupportRevenueSet {n : ℕ} (μ : Fin n → Measure ℝ)
    (h0 : ∀ i, μ i (Iio 0) = 0) (M : Mechanism n) (hM : M.IsBayesOptimalCandidate μ)
    (hm : ∀ i, Measurable fun v => M.alloc v i) :
    M.revenue μ ∈ TriangularFrontier.optimalSupportRevenueSet μ := by
  obtain ⟨S, hS⟩ := (isBayesianAdmissible_of_candidate μ M hM hm).exists_isSupportAdmissible h0
  exact ⟨S, _, _, hS, rfl⟩

end SharpOptCrosswalk
