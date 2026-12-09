/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# SNP association conditioned on local ancestry

In a case–control sample from a two-way admixed population with ancestral populations `A` and
`E`, each individual has, at a typed biallelic SNP, a local ancestry `AA`, `AE` or `EE` (how many
of its two chromosomes at the SNP have each ancestry) and a genotype with two, one or no reference
alleles. The SNP1 score of Pasaniuc et al. tests the allelic odds ratio `R = 1`, assumed the same
on both ancestries, by a likelihood ratio in which every chromosome contributes the
reference-allele frequency of its own ancestry, with the control frequencies `p_A`, `p_E` as
nuisance parameters and the case frequencies the control frequencies tilted by the odds ratio,
`R p / (1 - p + R p)`. This module defines the likelihood `snp1Likelihood` and the statistic
`snp1Stat`.

## Main definitions

* `snp1Likelihood RR RV VV R pA pE`: the allele-count likelihood of the genotype counts.
* `snp1Stat RR RV VV`: twice the logarithm of the ratio of the suprema of the likelihood over
  all parameters and over the parameters with `R = 1`.

## Implementation notes

* Local ancestry is encoded by the number of chromosomes of ancestry `E` at the SNP: `0` for
  `AA`, `1` for `AE` and `2` for `EE`. The phenotype is `true` for cases and `false` for
  controls.
* The exponents are real numbers: an `AE` individual with one reference allele, whose phase is
  not known, is credited with half a reference allele and half a variant allele on each ancestry,
  that is, with the factor `(p_A (1 - p_A) p_E (1 - p_E)) ^ (1 / 2)` rather than the phase sum
  `p_A (1 - p_E) + (1 - p_A) p_E`, where `p_A` and `p_E` are the frequencies of its phenotype.
* The source maximizes the log-likelihood over `R`, `p_A` and `p_E` without naming their ranges.
  Here `R > 0` and `p_A, p_E ∈ [0, 1]`, and suprema replace maxima, which need not be attained:
  for instance, if no case carries a variant allele and the controls do, the likelihood increases
  with `R`. For parameters in these ranges every factor of the likelihood lies in `[0, 1]`, so
  both suprema are finite, and the supremum with `R = 1` is positive; the tests prove this and
  that the statistic is nonnegative.
* The source calls the statistic a `χ²` likelihood-ratio test with one degree of freedom; that
  limit law is not stated here.

## References

* B. Pasaniuc, N. Zaitlen, G. Lettre et al., *Enhanced statistical tests for GWAS in admixed
  populations: assessment using African Americans from CARe and a Breast Cancer Consortium*,
  PLoS Genetics 7(4) (2011), e1001371, <https://doi.org/10.1371/journal.pgen.1001371>, read in
  its full text on Europe PMC (PMC3080860), whose equations are the publisher's images: Methods,
  "SNP1: SNP association conditioned on local ancestry" and "Optimization algorithm for
  association statistics for case-control phenotypes".
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.AdmixtureAssociation

/-- **SNP1 likelihood.** For a case–control sample from a population admixed from ancestral
populations `A` and `E`, typed at one biallelic SNP, let `RR X Y`, `RV X Y` and `VV X Y` be the
numbers of individuals with local ancestry `X` and phenotype `Y` that carry two, one and no
reference alleles, where `X` is the number of chromosomes of ancestry `E` at the SNP (`0` for
`AA`, `1` for `AE`, `2` for `EE`) and `Y` is `true` for cases and `false` for controls. For an
allelic odds ratio `R` and reference-allele frequencies `pA` and `pE` in controls on chromosomes
of ancestry `A` and `E`, the frequency on ancestry `a` is `p_a` in controls and
`R p_a / (1 - p_a + R p_a)` in cases. The likelihood is the product over both phenotypes of three
factors, with real powers:
* for `AA`, the `A`-frequency to the power `2 RR + RV` times one minus it to the power
  `2 VV + RV`;
* for `AE`, the `A`-frequency to the power `RR + RV / 2` times one minus it to the power
  `VV + RV / 2`, times the `E`-frequency and one minus it to the same powers;
* for `EE`, the `E`-frequency to the power `2 RR + RV` times one minus it to the power
  `2 VV + RV`.

Source: B. Pasaniuc, N. Zaitlen, G. Lettre et al., "Enhanced statistical tests for GWAS in
admixed populations: assessment using African Americans from CARe and a Breast Cancer
Consortium", PLoS Genetics 7(4) (2011), e1001371, Methods, "SNP1: SNP association conditioned on
local ancestry" (the likelihood and the case frequencies). -/
noncomputable def snp1Likelihood (RR RV VV : Fin 3 → Bool → ℕ) (R pA pE : ℝ) : ℝ :=
  let freq (p : ℝ) (y : Bool) : ℝ := if y then R * p / (1 - p + R * p) else p
  ∏ y : Bool,
    (freq pA y ^ ((2 * RR 0 y + RV 0 y : ℕ) : ℝ) *
        (1 - freq pA y) ^ ((2 * VV 0 y + RV 0 y : ℕ) : ℝ)) *
      (freq pA y ^ ((RR 1 y : ℝ) + RV 1 y / 2) * (1 - freq pA y) ^ ((VV 1 y : ℝ) + RV 1 y / 2) *
        (freq pE y ^ ((RR 1 y : ℝ) + RV 1 y / 2) *
          (1 - freq pE y) ^ ((VV 1 y : ℝ) + RV 1 y / 2))) *
      (freq pE y ^ ((2 * RR 2 y + RV 2 y : ℕ) : ℝ) *
        (1 - freq pE y) ^ ((2 * VV 2 y + RV 2 y : ℕ) : ℝ))

/-- **SNP association conditioned on local ancestry.** For the genotype counts `RR`, `RV` and
`VV` of `snp1Likelihood`, twice the logarithm of the ratio of two suprema of the likelihood: over
allelic odds ratios `R > 0` and control frequencies `pA` and `pE` in `[0, 1]`, and over `pA` and
`pE` in `[0, 1]` with `R = 1`.

Source: B. Pasaniuc, N. Zaitlen, G. Lettre et al., "Enhanced statistical tests for GWAS in
admixed populations: assessment using African Americans from CARe and a Breast Cancer
Consortium", PLoS Genetics 7(4) (2011), e1001371, Methods, "SNP1: SNP association conditioned on
local ancestry" (the statistic). -/
noncomputable def snp1Stat (RR RV VV : Fin 3 → Bool → ℕ) : ℝ :=
  2 * Real.log
    (sSup {x | ∃ R pA pE : ℝ, 0 < R ∧ pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
        snp1Likelihood RR RV VV R pA pE = x} /
      sSup {x | ∃ pA pE : ℝ, pA ∈ Set.Icc 0 1 ∧ pE ∈ Set.Icc 0 1 ∧
        snp1Likelihood RR RV VV 1 pA pE = x})

end Domains.Biology.StatisticalGenetics.AdmixtureAssociation
