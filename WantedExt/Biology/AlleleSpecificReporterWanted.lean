/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.NegativeBinomial
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Card

@[expose] public section

namespace WantedExt.Biology.AlleleSpecificReporterWanted

/-- Alternative is encoded as one and reference as zero. -/
def alleleIndicator {ι : Type*} (carriesAlt : ι → Bool) (i : ι) : ℝ :=
  if carriesAlt i then 1 else 0

/-- Expected RNA count computed from the count probabilities. -/
noncomputable def expectedRNA {ι : Type*} (mass : ι → ℕ → ℝ) (i : ι) : ℝ :=
  ∑' k : ℕ, (k : ℝ) * mass i k

/-- Expected RNA expression per plasmid DNA read. -/
noncomputable def expressionPerPlasmid {ι : Type*} (mass : ι → ℕ → ℝ)
    (plasmidCount : ι → ℕ) (i : ι) : ℝ :=
  expectedRNA mass i / (plasmidCount i : ℝ)

/-- For one biallelic SNP, RNA counts follow negative-binomial regression with a
logarithmic link and log plasmid DNA count as offset. The intercept is the reference
allele's log expected expression per plasmid, and the allele coefficient is the log
fold change from reference to alternative. Testing equal allelic expression is
therefore testing that the allele coefficient is zero.

The assay library is the finite set `plasmids` of distinct barcoded plasmid identities
whose fragments overlap this SNP. Only SNPs with strictly more than fifteen such
plasmids carrying each allele are tested (`hRef` and `hAlt`); DNA reads are not the
eligibility count. Positive DNA counts are required for the logarithmic offset, and
positive size is the negative-binomial parameter domain. Both regression coefficients
are unrestricted real numbers, and the size parameter remains a free nuisance parameter.
`mass i k` is the probability of RNA count `k` for plasmid `i`; expectations are computed
from those probabilities rather than identified with observed count ratios.

Source: T. Morova et al., "Optimized high-throughput screening of non-coding variants
identified from genome-wide association studies", Nucleic Acids Research 51 (2023),
e18, Materials and Methods, "Testing bi-allelic activity" and "Empirical type-I error
for NBR", https://doi.org/10.1093/nar/gkac1198. -/
theorem_wanted allele_specific_reporter_activity {ι : Type*} (plasmids : Finset ι)
    (carriesAlt : ι → Bool) (plasmidCount : ι → ℕ) (mass : ι → ℕ → ℝ)
    (β₀ β₁ θ : ℝ) (hθ : 0 < θ)
    (hDNA : ∀ i ∈ plasmids, 0 < plasmidCount i)
    (hRef : 15 < (plasmids.filter fun i => carriesAlt i = false).card)
    (hAlt : 15 < (plasmids.filter fun i => carriesAlt i = true).card)
    (hModel : ∀ i ∈ plasmids, ∀ k : ℕ,
      mass i k = ProbabilityTheory.negBinomialReal θ
        (Real.exp (β₀ + β₁ * alleleIndicator carriesAlt i +
          Real.log (plasmidCount i : ℝ))) k) :
    (∀ i ∈ plasmids, (∀ k : ℕ, 0 ≤ mass i k) ∧ HasSum (mass i) 1 ∧
      Summable (fun k : ℕ => (k : ℝ) * mass i k) ∧
      Real.log (expectedRNA mass i) =
        β₀ + β₁ * alleleIndicator carriesAlt i + Real.log (plasmidCount i : ℝ)) ∧
    (∀ i ∈ plasmids, carriesAlt i = false →
      Real.log (expressionPerPlasmid mass plasmidCount i) = β₀) ∧
    (∀ i ∈ plasmids, ∀ r ∈ plasmids, carriesAlt i = true → carriesAlt r = false →
      Real.log (expressionPerPlasmid mass plasmidCount i /
        expressionPerPlasmid mass plasmidCount r) = β₁) ∧
    ((∀ i ∈ plasmids, ∀ r ∈ plasmids, carriesAlt i = true → carriesAlt r = false →
      expressionPerPlasmid mass plasmidCount i =
        expressionPerPlasmid mass plasmidCount r) ↔ β₁ = 0)

end WantedExt.Biology.AlleleSpecificReporterWanted
