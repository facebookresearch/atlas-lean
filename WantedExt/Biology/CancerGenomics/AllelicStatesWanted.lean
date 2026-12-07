/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.AllelicStates
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Allelic copy-number state space and genotype classes

At total copy number `h`, the admissible minor copy numbers are exactly the natural numbers
`g` satisfying `g ≤ h` and `g ≤ h - g` (`minorCounts`), and the genotype classes of a biallelic
SNP in state `(g, h)` are its `B`-allele counts `{0, g, h - g, h}` (`genotypeClasses`): `0` and
`h` from the germline homozygotes, `g` and `h - g` from the two parental orientations of a
germline heterozygote.

Source: C. D. Greenman, G. Bignell, A. Butler, S. Edkins, J. Hinton, D. Beare, et al.,
*PICNIC: an algorithm to predict absolute allelic copy number variation with microarray
cancer data*, Biostatistics 11 (2010), 164–175, Section 2 and Section 3 with Table 1,
https://doi.org/10.1093/biostatistics/kxp045 (open access: PMC2800165).
-/

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.AllelicStatesWanted

open Domains.Biology.CancerGenomics.AllelicStates

/-- **Allelic copy-number state space and genotype classes** (Greenman et al., Sections 2
and 3 with Table 1). A segment of total copy number `h` carries `g` copies of one parental
haplotype and `h - g` of the other with `g ≤ h - g`; `(g, h)` is the allelic copy-number
state. Membership in `minorCounts h` is equivalent to `g ≤ h` and `g ≤ h - g`, with
nonnegativity supplied by `ℕ` and `g ≤ h` making natural subtraction exact. For fixed `h`
there are `⌊h/2⌋ + 1` states, and the states with `h ≤ H` number
`∑_{h=0}^{H} (⌊h/2⌋ + 1)`. The `B`-allele counts `{0, g, h - g, h}` number `1` if `h = 0`
(homozygous deletion), `2` if `h ≥ 1` and `g = 0` (loss of heterozygosity), `3` if
`2 * g = h` with `g ≥ 1` (balanced state), and `4` if `1 ≤ g < h - g`. A germline
heterozygous SNP, of `B`-allele count `g` or `h - g`, is heterozygous (`0 < b` and `b < h`)
after the change if and only if `g ≥ 1`. Loss of heterozygosity (`g = 0`) is admissible at
every total copy number `h`, including copy-neutral loss of heterozygosity at `h = 2`.

Source: C. D. Greenman et al., Biostatistics 11 (2010), 164–175, Section 2 and Section 3
with Table 1, https://doi.org/10.1093/biostatistics/kxp045 (open access: PMC2800165). -/
public theorem_wanted allelicStateSpace_genotypeClasses :
    (∀ g h : ℕ, g ∈ minorCounts h ↔ g ≤ h ∧ g ≤ h - g)
      ∧ (∀ h : ℕ, (minorCounts h).card = h / 2 + 1)
      ∧ (∀ H : ℕ, (statesUpTo H).card = ∑ h ∈ Finset.range (H + 1), (h / 2 + 1))
      ∧ (∀ g h : ℕ, g ∈ minorCounts h →
          (genotypeClasses g h).card =
            if h = 0 then 1 else if g = 0 then 2 else if 2 * g = h then 3 else 4)
      ∧ (∀ g h b : ℕ, g ∈ minorCounts h →
          (b = g ∨ b = h - g) → ((0 < b ∧ b < h) ↔ 1 ≤ g))
      ∧ ∀ h : ℕ, 0 ∈ minorCounts h

end WantedExt.Biology.CancerGenomics.AllelicStatesWanted
