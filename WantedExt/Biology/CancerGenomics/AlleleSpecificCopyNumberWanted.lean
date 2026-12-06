/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.Absolute
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Allele-specific copy number from logR and BAF under purity and ploidy

A tumour sample of purity `ρ ∈ (0, 1]` mixes cancer cells of ploidy `ψ > 0` with diploid normal
cells. At a site where the normal cells are heterozygous, let the cancer cells carry `n₁` copies
of allele 1 and `n₂` copies of allele 2. In the noise-free model the coverage relative to the
sample average, `2 ^ logR`, is the relative copy ratio of the total copy number `n₁ + n₂`
(`copyRatio ρ ψ (n₁ + n₂)`), and the fraction of reads from allele 1, the B-allele frequency
`BAF`, is the expected allelic fraction of a heterozygous germline variant present in `n₁`
copies per cancer cell (`germlineAF ρ (n₁ + n₂) n₁`).

Then `(n₁, n₂)` is uniquely determined by `(logR, BAF)` wherever the total copy number of the
sample, `mixCopy ρ (n₁ + n₂) = ρ * (n₁ + n₂) + 2 * (1 - ρ)`, is positive, which holds
automatically when `ρ < 1`; for a pure tumour (`ρ = 1`) it excludes only `n₁ = n₂ = 0`, where
the site yields no reads. The recovery formulas are
`n₁ = (ρ - 1 + BAF * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ`,
`n₂ = (ρ - 1 - (BAF - 1) * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ`, and in particular
`n₁ + n₂ = (2 ^ logR * (2 * (1 - ρ) + ρ * ψ) - 2 * (1 - ρ)) / ρ`.

Copy numbers are natural numbers; `logR` is the base-2 logarithm of the copy ratio.

## References

* N. McGranahan et al., *Allele-specific HLA loss and immune escape in lung cancer evolution*,
  Cell 171 (2017), 1259–1271, STAR Methods (LOHHLA algorithm, Steps 4–5),
  <https://doi.org/10.1016/j.cell.2017.10.001>, PMCID: PMC5720478.
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.AlleleSpecificCopyNumberWanted

open MathlibExt.Biology.CancerGenomics.Absolute

/-- **Allele-specific copy number from logR and BAF under purity and ploidy** (McGranahan et al.
2017, STAR Methods, LOHHLA Steps 4–5). Let the purity satisfy `0 < ρ ≤ 1` and the cancer-cell
ploidy `0 < ψ`, and let the cancer cells carry `n₁` copies of allele 1 and `n₂` copies of allele
2, natural numbers, at a site where the diploid normal cells are heterozygous. Then:

* the total copy number `mixCopy ρ (n₁ + n₂)` is positive exactly when `ρ < 1` or `n₁` and `n₂`
  are not both `0`;
* on the pairs where it is positive, `(n₁, n₂) ↦ (logR, BAF)`, that is
  `(n₁, n₂) ↦ (Real.logb 2 (copyRatio ρ ψ (n₁ + n₂)), germlineAF ρ (n₁ + n₂) n₁)`, is injective;
* for such a pair, all real `logR` and `BAF` with `2 ^ logR = copyRatio ρ ψ (n₁ + n₂)` and
  `BAF = germlineAF ρ (n₁ + n₂) n₁` satisfy the recovery formulas for `n₁`, `n₂` and `n₁ + n₂`.

Source: N. McGranahan et al., "Allele-specific HLA loss and immune escape in lung cancer
evolution", Cell 171 (2017), 1259–1271, STAR Methods (LOHHLA algorithm, Steps 4–5),
https://doi.org/10.1016/j.cell.2017.10.001 (PMCID: PMC5720478). -/
public theorem_wanted alleleSpecificCopyNumber_of_logR_baf {ρ ψ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hψ : 0 < ψ) :
    (∀ n₁ n₂ : ℕ, 0 < mixCopy ρ (n₁ + n₂) ↔ ρ < 1 ∨ ¬(n₁ = 0 ∧ n₂ = 0)) ∧
    Set.InjOn
      (fun n : ℕ × ℕ =>
        (Real.logb 2 (copyRatio ρ ψ (n.1 + n.2)), germlineAF ρ (n.1 + n.2) n.1))
      {n | 0 < mixCopy ρ (n.1 + n.2)} ∧
    ∀ (n₁ n₂ : ℕ) (logR baf : ℝ), 0 < mixCopy ρ (n₁ + n₂) →
      (2 : ℝ) ^ logR = copyRatio ρ ψ (n₁ + n₂) → baf = germlineAF ρ (n₁ + n₂) n₁ →
      (n₁ : ℝ) = (ρ - 1 + baf * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ ∧
      (n₂ : ℝ) = (ρ - 1 - (baf - 1) * 2 ^ logR * (2 * (1 - ρ) + ρ * ψ)) / ρ ∧
      (n₁ : ℝ) + n₂ = (2 ^ logR * (2 * (1 - ρ) + ρ * ψ) - 2 * (1 - ρ)) / ρ

end WantedExt.Biology.CancerGenomics.AlleleSpecificCopyNumberWanted
