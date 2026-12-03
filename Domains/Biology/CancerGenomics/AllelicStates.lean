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

/-- Admissible minor counts at a fixed total. -/
def minorCounts (h : ℕ) : Finset ℕ := Finset.range (h / 2 + 1)

/-- The range bound is exactly the minor/major ordering, including deletion at total zero. -/
theorem mem_minorCounts_iff {g h : ℕ} : g ∈ minorCounts h ↔ g ≤ h ∧ g ≤ h - g := by
  simp only [minorCounts, Finset.mem_range]
  omega

/-- Number of states at a specified total. -/
theorem card_minorCounts (h : ℕ) : (minorCounts h).card = h / 2 + 1 := Finset.card_range _

/-- The states of total at most `H`, indexed by total and then minor count. -/
def statesUpTo (H : ℕ) : Finset (Σ _ : ℕ, ℕ) := (Finset.range (H + 1)).sigma minorCounts

/-- Counting by total includes both the zero state and the upper endpoint. -/
theorem card_statesUpTo (H : ℕ) :
    (statesUpTo H).card = ∑ h ∈ Finset.range (H + 1), (h / 2 + 1) := by
  simp [statesUpTo, Finset.card_sigma, card_minorCounts]

/-- Possible B-allele counts from the two germline homozygotes and both parental
orientations of a heterozygote. A finite set identifies coincident counts. -/
def genotypeClasses (g h : ℕ) : Finset ℕ := {0, g, h - g, h}

/-- There is one class for deletion, two for positive total with no minor copy, three
for a balanced nonzero state, and four when both parental counts are positive and unequal. -/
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

/-- A germline heterozygote retains both alleles precisely when its minor count is positive,
regardless of which parent carries B. -/
theorem heterozygous_iff (g h : ℕ) (hg : g ∈ minorCounts h) (b : ℕ)
    (hb : b = g ∨ b = h - g) : (0 < b ∧ b < h) ↔ 1 ≤ g := by
  obtain ⟨hle, hord⟩ := mem_minorCounts_iff.mp hg
  omega

end Domains.Biology.CancerGenomics.AllelicStates
