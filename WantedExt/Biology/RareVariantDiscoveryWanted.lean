/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.BinomialEventCount

/-! # Binomial discovery probabilities for rare alleles and genotypes -/

@[expose] public section

namespace WantedExt.Biology.RareVariantDiscovery

open MeasureTheory ProbabilityTheory

/-- **Rare-allele and rare-genotype discovery** (Wendl and Wilson, Theorems 1 and 2).

For each diploid sample `i`, `A i j` is the event that chromosome `j` carries the allele,
`C i j` is the event that the position meets the read-coverage threshold on that chromosome,
and `G i` is the event that the sample has the genotype. Here `φ` is the frequency of the
allele or genotype in the respective model and `c` is the common coverage probability.

For the allele, detection means a covered allele on at least one chromosome. Within a sample
all four presence and coverage events are jointly independent, giving detection probability
`2 * φ * c - φ ^ 2 * c ^ 2`. For the genotype, detection requires both chromosomes to be covered
and the genotype to be present. These three events are jointly independent, giving probability
`φ * c ^ 2`. Independence of the sampled trials is used at the level of their detection events.
The conclusions give the single-sample probabilities, every atom of the binomial count law,
and the upper tail at `cutoff`, including cutoffs above the number of samples.

Source: M. C. Wendl and R. K. Wilson, "The theory of discovering rare variants via DNA
sequencing", BMC Genomics 10 (2009), 485, https://doi.org/10.1186/1471-2164-10-485. -/
theorem_wanted measureReal_rareVariantDiscovery {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (n cutoff : ℕ) (φ c : unitInterval)
    (A C : Fin n → Fin 2 → Set Ω) (G : Fin n → Set Ω)
    (hC : ∀ i j, MeasurableSet (C i j)) (hc : ∀ i j, μ.real (C i j) = (c : ℝ)) :
    let dAllele (i : Fin n) := (A i 0 ∩ C i 0) ∪ (A i 1 ∩ C i 1)
    let dGenotype (i : Fin n) := G i ∩ C i 0 ∩ C i 1
    let pAllele : ℝ := 2 * (φ : ℝ) * (c : ℝ) - (φ : ℝ) ^ 2 * (c : ℝ) ^ 2
    let pGenotype : ℝ := (φ : ℝ) * (c : ℝ) ^ 2
    ((∀ i j, MeasurableSet (A i j)) →
      (∀ i j, μ.real (A i j) = (φ : ℝ)) →
      (∀ i, iIndepSet (Sum.elim (A i) (C i)) μ) →
      iIndepSet dAllele μ →
      (∀ i, μ.real (dAllele i) = pAllele) ∧
      (∀ k : ℕ, μ.real {ω | {i | ω ∈ dAllele i}.ncard = k} =
        (n.choose k : ℝ) * pAllele ^ k * (1 - pAllele) ^ (n - k)) ∧
      μ.real {ω | cutoff ≤ {i | ω ∈ dAllele i}.ncard} = binomTail n cutoff pAllele) ∧
    ((∀ i, MeasurableSet (G i)) →
      (∀ i, μ.real (G i) = (φ : ℝ)) →
      (∀ i, iIndepSet (fun j : Option (Fin 2) => j.elim (G i) (C i)) μ) →
      iIndepSet dGenotype μ →
      (∀ i, μ.real (dGenotype i) = pGenotype) ∧
      (∀ k : ℕ, μ.real {ω | {i | ω ∈ dGenotype i}.ncard = k} =
        (n.choose k : ℝ) * pGenotype ^ k * (1 - pGenotype) ^ (n - k)) ∧
      μ.real {ω | cutoff ≤ {i | ω ∈ dGenotype i}.ncard} = binomTail n cutoff pGenotype)

end WantedExt.Biology.RareVariantDiscovery
