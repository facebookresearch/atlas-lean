/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.IBDScore

@[expose] public section

namespace WantedExt.Biology.IBDScoreWanted

open Finset MeasureTheory ProbabilityTheory
open Domains.Biology.PopulationGenetics.IBDScore

/-- The IBD score of `n ≥ 2` diploid individuals averages windowed IBD sharing over unordered
haplotype pairs from different individuals. Its denominator counts exactly these pairs:
`C(2n, 2) - n = 2n(n - 1) = 4 C(n, 2)`.

For exchangeable haplotypes, every eligible pair has the same expected windowed length, and
the expected score equals that length for every sample size `n ≥ 2`. Exchangeability is expressed
by invariance of the joint family of windowed lengths under every haplotype permutation.
Expectations use a probability measure; the reference pair's windowed length is integrable,
so the common expectation is finite. No independence is required.

Haplotypes use zero-based labels `Fin n × Fin 2`. Segment lengths are in centimorgans and the
closed window is applied to each segment before summing; the source uses `[3, 20]` cM.
Ratios of group scores compare their windowed IBD sharing as an indicator of founder-event
strength, for example relative to Finns.

Source: N. Nakatsuka, P. Moorjani, N. Rai et al., "The promise of discovering population-specific
disease-associated genes in South Asia", Nature Genetics 49 (2017), 1403–1407, main text and
Online Methods, "Phasing, IBD Detection, and IBD Score Algorithm",
https://doi.org/10.1038/ng.3917 (PMC5675555). -/
public theorem_wanted ibdScore_count_and_expectation (n : ℕ) (hn : 2 ≤ n) :
    #(betweenPairs n) + n = (2 * n).choose 2 ∧
    #(betweenPairs n) = (2 * n).choose 2 - n ∧
    (2 * n).choose 2 - n = 2 * n * (n - 1) ∧
    2 * n * (n - 1) = 4 * n.choose 2 ∧
    ∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (ℓmin ℓmax : ℝ) (seg : Ω → Sym2 (Fin n × Fin 2) → Multiset ℝ)
      (p₀ : Sym2 (Fin n × Fin 2)) (hp₀ : p₀ ∈ betweenPairs n) (meanLength : ℝ)
      (hint : Integrable (fun ω ↦ windowedLength ℓmin ℓmax (seg ω p₀)) μ)
      (hmean₀ : ∫ ω, windowedLength ℓmin ℓmax (seg ω p₀) ∂μ = meanLength)
      (hexch : ∀ σ : Equiv.Perm (Fin n × Fin 2),
        IdentDistrib (fun ω p ↦ windowedLength ℓmin ℓmax (seg ω (p.map σ)))
          (fun ω p ↦ windowedLength ℓmin ℓmax (seg ω p)) μ μ),
      (∀ p ∈ betweenPairs n, ∫ ω, windowedLength ℓmin ℓmax (seg ω p) ∂μ = meanLength) ∧
        ∫ ω, ibdScore n ℓmin ℓmax (seg ω) ∂μ = meanLength

end WantedExt.Biology.IBDScoreWanted
