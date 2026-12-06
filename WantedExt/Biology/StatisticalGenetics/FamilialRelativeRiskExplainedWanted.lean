/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.FamilialRelativeRiskExplained
public import Domains.Biology.StatisticalGenetics.RischRecurrenceRecurrenceRatioPi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.FamilialRelativeRiskExplainedWanted

open Finset Filter Asymptotics
open scoped Topology
open WantedExt.Biology.StatisticalGenetics.RischRecurrenceWanted
open MathlibExt.Biology.StatisticalGenetics.PearsonLimit (hweProb)
open Domains.Biology.StatisticalGenetics.RischRecurrenceLogAdditive
open Domains.Biology.StatisticalGenetics.FamilialRelativeRiskExplained (proportionExplained)

/-- **Familial relative risk explained under a log-additive model.** Finitely many independent
biallelic loci have allele frequencies `p_i ∈ [0, 1]`, Hardy–Weinberg genotype laws and
penetrances `c_i · exp(β_i · g)` with `c_i > 0` and values at most `1`. Independence is expressed
by the product genotype and relative-pair laws below. First-degree relatives have nonnegative
identical-by-descent probabilities summing to `1` and `k₁ + 2 k₂ = 1`; this includes parent–child
pairs `(0, 1, 0)` and full siblings `(1/4, 1/2, 1/4)`.

Their multilocus recurrence-risk ratio is the product of the locus ratios, using Risch's
`recurrenceRatio_pi`. The approximation `ln λ_i ≈ p_i (1 - p_i) β_i²` is interpreted as an
error `O(b³)` as the per-allele effect `b → 0`. These genotype and relative-pair assumptions
make the approximation's model explicit.

For overall familial relative risk `lam > 1`, realized log odds ratio estimates `βhat i` and
nonnegative standard errors `τ i`, the estimate `λ_g` is `proportionExplained ... univ`, with
the corrected formula displayed in the final conjunct. The model parameter `β` is log relative
risk, estimated in the source by log odds ratios; equality of odds and risk is not asserted.

Source: E. L. Bao et al., "Inherited myeloproliferative neoplasm risk affects haematopoietic
stem cells", Nature 586 (2020), Methods, "Contribution of variants to overall familial
relative risk", <https://doi.org/10.1038/s41586-020-2786-7>. The asymptotic interpretation is
derived from the stated multiplicative risk model. -/
public theorem_wanted familialRelativeRisk_explained_logAdditive
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    {k₀ k₁ k₂ : ℝ} (hk₁ : 0 ≤ k₁) (hk₂ : 0 ≤ k₂) (hk : k₀ + k₁ + k₂ = 1)
    (hfirst : k₁ + 2 * k₂ = 1) (p β c βhat τ : ι → ℝ)
    (hp₀ : ∀ i, 0 ≤ p i) (hp₁ : ∀ i, p i ≤ 1) (hc : ∀ i, 0 < c i)
    (hf : ∀ i (g : Fin 3), c i * Real.exp (β i * (g : ℕ)) ≤ 1)
    (hτ : ∀ i, 0 ≤ τ i) (lam : ℝ) (hlam : 1 < lam) :
    recurrenceRatio (fun g : ι → Fin 3 => ∏ i, hweProb (p i) (g i))
        (fun g h : ι → Fin 3 => ∏ i, ibdPairLaw k₀ k₁ k₂ (p i) (g i) (h i))
        (fun g => ∏ i, c i * Real.exp (β i * (g i : ℕ))) =
      ∏ i, logAdditiveRecurrenceRatio k₀ k₁ k₂ (p i) (β i) ∧
    (∀ i, (fun b => Real.log (logAdditiveRecurrenceRatio k₀ k₁ k₂ (p i) b) -
        p i * (1 - p i) * b ^ 2) =O[𝓝 0] fun b => b ^ 3) ∧
    proportionExplained p βhat τ lam univ =
      (∑ i, p i * (1 - p i) * (βhat i ^ 2 - τ i ^ 2)) / Real.log lam

end WantedExt.Biology.StatisticalGenetics.FamilialRelativeRiskExplainedWanted
