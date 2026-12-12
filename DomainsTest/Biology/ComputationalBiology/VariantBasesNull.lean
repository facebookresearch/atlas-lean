/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.ComputationalBiology.VariantBasesNull

/-!
# Tests for the variant-base null and quality policy

`DomainsTest.Biology.VariantBasesNull.three_base_null_policy` derives the null mass,
upper-tail calling rule, and adjusted caller for a three-base column with qualities
10, 30, and 40, observed as two variants and one reference base. The Q20 policy discards
the first variant, retains the second, and preserves the reference quality.
`DomainsTest.Biology.VariantBasesNull.threshold_and_reference` checks retention at the
threshold and preservation of a reference quality below it.

Source: A. Wilm et al., "LoFreq: a sequence-quality aware, ultra-sensitive variant caller
for uncovering cell-population heterogeneity from high-throughput sequencing datasets",
Nucleic Acids Research 40 (2012), 11189–11201, Materials and Methods, "Modeling sequencing
error", Equation (1), and "Sequencing quality", https://doi.org/10.1093/nar/gks918.
-/

namespace DomainsTest.Biology.VariantBasesNull

open MeasureTheory ProbabilityTheory
open WantedExt.Biology.VariantBasesNullWanted
open Domains.Biology.StatisticalGenetics.ReadMixtureContamination
open scoped NNReal BigOperators

private theorem three_base_null_policy
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (E b : Fin 3 → Ω → Bool) (ω₀ : Ω)
    (hBernoulli : ∀ i, IsBernoulliRV (fun ω => if E i ω then 1 else 0) μ
      (phredErrorProb (![10, 30, 40] i)))
    (hIndep : iIndepFun E μ) (hMeas : ∀ i, Measurable (E i))
    (hCallsMeas : ∀ i, Measurable (b i)) (hNull : ∀ i, b i =ᵐ[μ] E i)
    (hObserved : b 0 ω₀ = true ∧ b 1 ω₀ = true ∧ b 2 ω₀ = false) :
    (∀ j : ℕ, μ.real {ω | (∑ i, if b i ω then (1 : ℕ) else 0) = j} =
      poissonBinomialPMF (fun i => phredErrorProb (![10, 30, 40] i)) j) ∧
    (callsVariant (fun i => phredErrorProb (![10, 30, 40] i)) 2 2 ↔
      μ.real {ω | 2 ≤ ∑ i, if b i ω then (1 : ℕ) else 0} < (0.025 : ℝ)) ∧
    adjustedQuality 10 (b 0 ω₀) = none ∧
    adjustedQuality 30 (b 1 ω₀) = some 20 ∧
    adjustedQuality 40 (b 2 ω₀) = some 40 ∧
    callerPValue ![0, phredErrorProb 20, phredErrorProb 40] 1 =
      poissonBinomialTail ![0, phredErrorProb 20, phredErrorProb 40] 1 ∧
    (callsVariant ![0, phredErrorProb 20, phredErrorProb 40] 1 2 ↔
      phredErrorProb 20 + phredErrorProb 40 - phredErrorProb 20 * phredErrorProb 40 <
        (0.025 : ℝ)) := by
  classical
  have h := variant_bases_poisson_binomial_null μ 3 ![10, 30, 40] E b ω₀
    hBernoulli hIndep hMeas hCallsMeas hNull 2 (by decide)
  dsimp only at h
  obtain ⟨h0, h1, h2⟩ := hObserved
  have hK : (∑ i : Fin 3, if b i ω₀ then (1 : ℕ) else 0) = 2 := by
    rw [Fin.sum_univ_three, h0, h1, h2]
    norm_num
  have hPolicy := h.2.2.2.2.2.2 20
  have hDiscard : adjustedQuality 10 (b 0 ω₀) = none := by
    exact (hPolicy.1 0).2 ⟨h0, by norm_num⟩
  have hRetain : adjustedQuality 30 (b 1 ω₀) = some 20 := by
    exact hPolicy.2.1 1 h1 (by norm_num)
  have hReference : adjustedQuality 40 (b 2 ω₀) = some 40 := by
    exact hPolicy.2.2.1 2 h2
  have hpT : (fun i : Fin 3 => (adjustedQuality (![10, 30, 40] i) (b i ω₀) 20).elim
      0 phredErrorProb) = ![0, phredErrorProb 20, phredErrorProb 40] := by
    funext i
    fin_cases i
    · change (adjustedQuality 10 (b 0 ω₀)).elim 0 phredErrorProb = 0
      rw [hDiscard]
      rfl
    · change (adjustedQuality 30 (b 1 ω₀)).elim 0 phredErrorProb = phredErrorProb 20
      rw [hRetain]
      rfl
    · change (adjustedQuality 40 (b 2 ω₀)).elim 0 phredErrorProb = phredErrorProb 40
      rw [hReference]
      rfl
  have hKT : (∑ i : Fin 3, if b i ω₀ = true ∧ 20 ≤ (![10, 30, 40] : Fin 3 → ℝ≥0) i then 1 else 0) =
      (1 : ℕ) := by
    rw [Fin.sum_univ_three, h0, h1, h2]
    change (if true = true ∧ (20 : ℝ≥0) ≤ 10 then 1 else 0) +
      (if true = true ∧ (20 : ℝ≥0) ≤ 30 then 1 else 0) +
      (if false = true ∧ (20 : ℝ≥0) ≤ 40 then 1 else 0) = (1 : ℕ)
    norm_num
  have hAdjusted := hPolicy.2.2.2
  rw [hpT, hKT] at hAdjusted
  have hMass : callerPValue ![0, phredErrorProb 20, phredErrorProb 40] 1 =
      phredErrorProb 20 + phredErrorProb 40 - phredErrorProb 20 * phredErrorProb 40 := by
    norm_num [callerPValue, callerMass, Finset.sum_Icc_succ_top]
    ring
  refine ⟨fun j => (h.2.1 j).1, ?_, hDiscard, hRetain, hReference, hAdjusted.1, ?_⟩
  · simpa only [hK, Nat.cast_ofNat, show (0.05 : ℝ) / 2 = 0.025 by norm_num] using
      h.2.2.2.2.1.2.2.2.2
  · simpa only [← hAdjusted.1, hMass, Nat.cast_ofNat,
      show (0.05 : ℝ) / 2 = 0.025 by norm_num] using hAdjusted.2

private theorem threshold_and_reference :
    adjustedQuality 20 true = some 20 ∧ adjustedQuality 10 false = some 10 := by
  norm_num only [adjustedQuality]
  exact ⟨rfl, rfl⟩

end DomainsTest.Biology.VariantBasesNull
