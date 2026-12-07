/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.StatisticalGenetics.GoodTuring
public import Mathlib.Order.Interval.Finset.Nat

/-! # Sample coverage and coverage-based haplotype richness estimators -/

@[expose] public section

namespace WantedExt.Biology.HaplotypeCoverageWanted

open Finset WantedExt.Biology.StatisticalGenetics.GoodTuringWanted

/-- The number of haplotype classes represented in the database. -/
def observedRichness {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (ω : Fin n → α) : ℕ :=
  #{a | 0 < count ω a}

/-- The population probability of the classes represented in the database. -/
noncomputable def sampleCoverage {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}
    (p : α → ℝ) (ω : Fin n → α) : ℝ :=
  ∑ a with 0 < count ω a, p a

/-- Good–Turing's coverage estimate from sample size and number of singleton classes. -/
noncomputable def coverageEstimate (n singletons : ℕ) : ℝ :=
  1 - (singletons : ℝ) / (n : ℝ)

/-- The richness estimate under the equal-frequency model. -/
noncomputable def equalFrequencyRichness (d : ℕ) (coverage : ℝ) : ℝ :=
  (d : ℝ) / coverage

/-- Estimated squared coefficient of variation, using frequency classes `1, …, k`.
Subtraction in the second factorial moment and its denominator is real subtraction. -/
noncomputable def squaredHeterogeneityEstimate (n d : ℕ) (coverage : ℝ)
    (f : ℕ → ℕ) (k : ℕ) : ℝ :=
  max ((d : ℝ) / coverage *
    (∑ j ∈ Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * (f j : ℝ)) /
      ((n : ℝ) * ((n : ℝ) - 1)) - 1) 0

/-- The coverage-based richness estimate with estimated heterogeneity correction. -/
noncomputable def correctedRichness (n d : ℕ) (coverage gammaSq : ℝ) : ℝ :=
  (d : ℝ) / coverage + (n : ℝ) * (1 - coverage) / coverage * gammaSq

/-- Sample coverage and the Good–Turing, equal-frequency, and heterogeneity-adjusted
haplotype richness estimators, including the abundant/rare refinement. Frequency sums start
at one, so unobserved classes are excluded. The population is finite with nonnegative
probabilities summing to one. Richness formulas require sample size greater than one and
positive estimated coverage; the rare formulas have the corresponding conditional domain.

The equal-frequency model motivates `equalFrequencyRichness`. The algebraic reduction of
`correctedRichness` is stated when the estimated squared coefficient of variation is zero;
equal population probabilities do not imply that every sample has zero estimated variation.
The rare refinement applies the same correction to rare-class quantities only, adding the
observed abundant classes without correction. The customary threshold is the instance `k = 10`.
These are estimator formulas, not identities between estimates and true population richness.
Good's exact expectation identity is supplied by the imported `expect_missingMass` prerequisite.

Source: T. Egeland and A. Salas, "Estimating haplotype frequency and coverage of databases",
PLoS ONE 3(12) (2008), e3988, Analysis, Eqs. (1)–(3), (5), and (8),
https://doi.org/10.1371/journal.pone.0003988, following Good (1953) and Chao and Lee (1992). -/
public theorem_wanted sample_coverage_and_richness_estimators
    {α : Type*} [Fintype α] [DecidableEq α] (p : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp₁ : ∑ a, p a = 1) (n : ℕ) (ω : Fin n → α)
    (hn : 1 < n) (hc : 0 < coverageEstimate n (freqOfFreq ω 1)) :
    let f := freqOfFreq ω
    let d := observedRichness ω
    let c := sampleCoverage p ω
    let cHat := coverageEstimate n (f 1)
    let nHat₀ := equalFrequencyRichness d cHat
    let gammaHatSq := squaredHeterogeneityEstimate n d cHat f n
    let nHat := correctedRichness n d cHat gammaHatSq
    d = ∑ j ∈ Icc 1 n, f j ∧
    n = ∑ j ∈ Icc 1 n, j * f j ∧
    c = (∑ a with 0 < count ω a, p a) ∧
    c = 1 - massSeen p ω 0 ∧
    cHat = 1 - (f 1 : ℝ) / (n : ℝ) ∧
    1 - cHat = (f 1 : ℝ) / (n : ℝ) ∧
    nHat₀ = (d : ℝ) / cHat ∧
    gammaHatSq = max ((d : ℝ) / cHat *
      (∑ j ∈ Icc 1 n, (j : ℝ) * ((j : ℝ) - 1) * (f j : ℝ)) /
        ((n : ℝ) * ((n : ℝ) - 1)) - 1) 0 ∧
    nHat = (d : ℝ) / cHat + (n : ℝ) * (1 - cHat) / cHat * gammaHatSq ∧
    (gammaHatSq = 0 → nHat = nHat₀) ∧
    (∀ k : ℕ, 1 ≤ k →
      let dAbun := #{a | k < count ω a}
      let dRare := #{a | 0 < count ω a ∧ count ω a ≤ k}
      let nRare := ∑ j ∈ Icc 1 k, j * f j
      let cRare := coverageEstimate nRare (f 1)
      let gammaRareSq := squaredHeterogeneityEstimate nRare dRare cRare f k
      let nSplit₀ := (dAbun : ℝ) + equalFrequencyRichness dRare cRare
      let nSplit := (dAbun : ℝ) + correctedRichness nRare dRare cRare gammaRareSq
      d = dAbun + dRare ∧
      dRare = ∑ j ∈ Icc 1 k, f j ∧
      nRare = (∑ a with 0 < count ω a ∧ count ω a ≤ k, count ω a) ∧
      cRare = 1 - (f 1 : ℝ) / (nRare : ℝ) ∧
      (1 < nRare → 0 < cRare →
        nSplit₀ = (dAbun : ℝ) + (dRare : ℝ) / cRare ∧
        gammaRareSq = max ((dRare : ℝ) / cRare *
          (∑ j ∈ Icc 1 k, (j : ℝ) * ((j : ℝ) - 1) * (f j : ℝ)) /
            ((nRare : ℝ) * ((nRare : ℝ) - 1)) - 1) 0 ∧
        nSplit = (dAbun : ℝ) + (dRare : ℝ) / cRare +
          (nRare : ℝ) * (1 - cRare) / cRare * gammaRareSq ∧
        (gammaRareSq = 0 → nSplit = nSplit₀)))

end WantedExt.Biology.HaplotypeCoverageWanted
