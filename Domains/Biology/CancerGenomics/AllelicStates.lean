/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Allelic copy-number states and genotype classes

At total copy number `h`, the minor count `g` is at most the major count `h - g`.
A genotype is represented by the count of its B alleles: at fixed `h`, the count of
A alleles is its complement. Thus coincident genotypes must be counted just once.

Source: Greenman et al., *PICNIC: an algorithm to predict absolute allelic copy number
variation with microarray cancer data*, Biostatistics 11 (2010), 164–175, §3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.AllelicStates

/-- **Admissible minor copy numbers.** For a natural number `h`, the minor copy numbers
admissible at total copy number `h`: the set `{0, 1, …, ⌊h/2⌋}` of natural numbers, that is
`Finset.range (h / 2 + 1)`, where `h / 2` is division in `ℕ`, rounding down. These are exactly
the `g` with `g ≤ h` and `g ≤ h - g`: the minor copy number `g` is at most the major copy
number `h - g`.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
def minorCounts (h : ℕ) : Finset ℕ := Finset.range (h / 2 + 1)

/-- **Characterization of admissible minor copy numbers.** For natural numbers `g` and `h`,
`g` lies in `{0, 1, …, ⌊h/2⌋}`, the set of admissible minor copy numbers at total copy number
`h`, if and only if `g ≤ h` and `g ≤ h - g`, that is, the minor copy number `g` is at most
the major copy number `h - g`. Given `g ≤ h`, `h - g` is the exact difference.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
theorem mem_minorCounts_iff {g h : ℕ} : g ∈ minorCounts h ↔ g ≤ h ∧ g ≤ h - g := by
  simp only [minorCounts, Finset.mem_range]
  omega

/-- **Number of allelic copy-number states at a fixed total.** For every natural number `h`,
there are `⌊h/2⌋ + 1` admissible minor copy numbers `g` at total copy number `h`, so
`⌊h/2⌋ + 1` allelic copy-number states `(g, h)`: the set `{0, 1, …, ⌊h/2⌋}` has `h / 2 + 1`
elements, where `h / 2` is division in `ℕ`, rounding down.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
theorem card_minorCounts (h : ℕ) : (minorCounts h).card = h / 2 + 1 := Finset.card_range _

/-- **Allelic copy-number states up to a total.** For a natural number `H`, the allelic
copy-number states `(g, h)` with total copy number `h ≤ H`, as the finite set of dependent
pairs `⟨h, g⟩`, total first, with `h ∈ {0, 1, …, H}` and `g` an admissible minor copy number
at total `h`, that is, `g ∈ {0, 1, …, ⌊h/2⌋}`.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
def statesUpTo (H : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range (H + 1)).sigma minorCounts

/-- **Number of allelic copy-number states up to a total.** For every natural number `H`,
the allelic copy-number states `(g, h)` with `h ≤ H` number `∑_{h=0}^{H} (⌊h/2⌋ + 1)`. The
sum runs over `h = 0, 1, …, H`, both ends included, and `⌊h/2⌋` is `h / 2`, division in `ℕ`,
rounding down.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
theorem card_statesUpTo (H : ℕ) :
    (statesUpTo H).card = ∑ h ∈ Finset.range (H + 1), (h / 2 + 1) := by
  simp [statesUpTo, Finset.card_sigma, card_minorCounts]

/-- **Genotype classes of an allelic copy-number state.** For natural numbers `g` and `h`,
the set `{0, g, h - g, h}` of the `B`-allele counts of the genotypes of a biallelic SNP in a
segment of state `(g, h)`: `0` and `h` come from the germline homozygotes `AA` and `BB`, and
`g` and `h - g` from the two parental orientations of a germline heterozygote `AB`. At total
`h`, a `B`-allele count `b` determines the genotype, which has `h - b` copies of `A`, and
equal counts are one element of the set. Here `h - g` is truncated subtraction in `ℕ`, equal
to `0` when `g > h`, so the set has this meaning only for `g ≤ h`, which holds for every
admissible minor copy number `g`.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
def genotypeClasses (g h : ℕ) : Finset ℕ := {0, g, h - g, h}

/-- **Number of genotype classes of an allelic copy-number state.** Let `g` be an admissible
minor copy number at total copy number `h`, that is, `g ≤ h` and `g ≤ h - g`. Then the set
`{0, g, h - g, h}` of genotype classes of the state `(g, h)` has `1` element if `h = 0`
(homozygous deletion), `2` if `h ≥ 1` and `g = 0` (loss of heterozygosity), `3` if `g ≥ 1`
and `g = h - g`, that is, `h = 2 * g` and `g ≥ 1` (balanced state), and `4` otherwise,
when `1 ≤ g < h - g`.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
theorem card_genotypeClasses (g h : ℕ) (hg : g ∈ minorCounts h) :
    (genotypeClasses g h).card =
      if h = 0 then 1 else if g = 0 then 2 else if g = h - g then 3 else 4 := by
  obtain ⟨hle, hord⟩ := mem_minorCounts_iff.mp hg
  by_cases h0 : h = 0
  · subst h
    have := Nat.eq_zero_of_le_zero hle
    subst g
    decide
  by_cases g0 : g = 0
  · subst g
    simp [genotypeClasses, h0, Ne.symm h0]
  have gp : 0 < h - g := by omega
  have gh : g ≠ h := by omega
  have mh : h - g ≠ h := by omega
  by_cases bal : g = h - g
  · simp [genotypeClasses, h0, g0, ← bal, Ne.symm g0, Ne.symm h0, gh]
  · simp [genotypeClasses, h0, g0, bal, Ne.symm g0, Ne.symm h0, gh, mh,
      Ne.symm (Nat.ne_of_gt gp)]

/-- **Retention of heterozygosity.** Let `g` be an admissible minor copy number at total copy
number `h`, that is, `g ≤ h` and `g ≤ h - g`, and let `b` be the `B`-allele count of a
germline heterozygous SNP in the state `(g, h)`: `b = g` or `b = h - g`, according to which
parental copy carries `B`. In either orientation, the SNP is heterozygous, `0 < b` and
`b < h`, if and only if `g ≥ 1`.

Source: C. D. Greenman et al., Biostatistics 11 (2010) 164–175, Section 3 and Table 1,
https://doi.org/10.1093/biostatistics/kxp045. -/
theorem heterozygous_iff (g h : ℕ) (hg : g ∈ minorCounts h) (b : ℕ)
    (hb : b = g ∨ b = h - g) : (0 < b ∧ b < h) ↔ 1 ≤ g := by
  obtain ⟨hle, hord⟩ := mem_minorCounts_iff.mp hg
  omega

end Domains.Biology.CancerGenomics.AllelicStates
