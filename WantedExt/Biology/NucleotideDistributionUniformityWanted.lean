/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.NucleotideDistributionUniformity

@[expose] public section

namespace WantedExt.Biology.NucleotideDistributionUniformityWanted

open Finset Domains.Biology.Omics.NucleotideDistributionUniformity
open Domains.Biology.Omics.NucleotideDistributionUniformity.distributionUniformity
open MathlibExt.Probability.FiniteProbability (sampleMean)

/-- Distribution uniformity for tandem repeat detection in a nonempty DNA word
`s : Fin n → Fin 4`, with `0 = A`, `1 = C`, `2 = G`, `3 = T`, at a positive period `p`.
Positions and columns are zero-based: `k % p = j` means that source position `k + 1`
lies in source column `j + 1`.

The imported CD matrix counts the occurrences of each nucleotide in each periodic column.
Its entries sum to `n` and have mean `n / (4p)`. The imported definitions are
`DU = ∑ α, ∑ j, (f α j - n / (4p))²`, `NDU = DU / n`, `CP = n / p`, and
`PR = (∑ j, max α, f α j) / n`, with real-valued division. Uniform entries give `DU = 0`.
A consensus unit chooses any most frequent nucleotide in each column; off-consensus entries
count mismatches, and `PR` is the fraction of positions matching that consensus.

When `p ∣ n`, each column sums to `n / p` and `NDU ≤ (3/4) CP`. A perfect tandem repeat
attains equality, with one entry `n / p` and three zero entries per column. Divisibility
is retained explicitly because the bound need not hold for an incomplete final copy.
Thus uniformity measures deviation from even counts and reaches the bound at perfect repeats.
The source uses peaks over a scan of periods to identify repeats, then reads the consensus,
copy number and perfect level from the matrix; its comparison with Fourier power spectra
does not specify a numerical background threshold or a statistical detection guarantee.

Source: Changchuan Yin, "Identification of repeats in DNA sequences using nucleotide
distribution uniformity", Journal of Theoretical Biology 412 (2017), 138–145,
https://doi.org/10.1016/j.jtbi.2016.10.013; arXiv:1608.00567v1 (2016), Section 2,
Definitions 2.1–2.6, Equations (1)–(10), Figure 1 and Algorithm 1,
https://doi.org/10.48550/arXiv.1608.00567. -/
public theorem_wanted distributionUniformity_spec (n p : ℕ) (s : Fin n → Fin 4)
    (hn : 0 < n) (hp : 0 < p) :
    (∑ α, ∑ j, cdMatrix s p α j = n) ∧
    (sampleMean (fun e : Fin 4 × Fin p => (cdMatrix s p e.1 e.2 : ℝ)) =
      n / (4 * p)) ∧
    (0 ≤ distributionUniformity s p) ∧
    ((∀ (α : Fin 4) (j : Fin p), (cdMatrix s p α j : ℝ) = n / (4 * p)) →
      distributionUniformity s p = 0) ∧
    (∃ d : Fin p → Fin 4, IsConsensus s p d) ∧
    (∀ (d : Fin p → Fin 4) (j : Fin p),
      ∑ α ∈ univ.erase (d j), cdMatrix s p α j =
        #{k : Fin n | (k : ℕ) % p = j ∧ s k ≠ d j}) ∧
    (∀ d : Fin p → Fin 4, IsConsensus s p d →
      perfectLevel s p = #{k : Fin n | ∃ j : Fin p, (k : ℕ) % p = j ∧ s k = d j} / n) ∧
    (p ∣ n →
      (∀ j : Fin p, ∑ α, cdMatrix s p α j = n / p) ∧
      normalized s p ≤ 3 / 4 * copyNumber n p ∧
      ∀ w : Fin p → Fin 4,
        (∀ (k : Fin n) (j : Fin p), (k : ℕ) % p = j → s k = w j) →
        (∀ j : Fin p, cdMatrix s p (w j) j = n / p ∧
          ∀ α : Fin 4, α ≠ w j → cdMatrix s p α j = 0) ∧
        normalized s p = 3 / 4 * copyNumber n p)

end WantedExt.Biology.NucleotideDistributionUniformityWanted
