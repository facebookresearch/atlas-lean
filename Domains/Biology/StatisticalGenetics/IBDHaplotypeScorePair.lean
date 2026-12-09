/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.IBDHaplotypeScore
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# IBD haplotype scores for a pair

The haplotype scores of both members of a pair, each `haplotypeScore` bundled with its bounds,
with the single-haplotype and mixed-haplotype consequences of `haplotypeScore_spec`.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094,
equations (1) and (2), section "Haplotype score classifier".
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.IBDHaplotypeScorePair

open WantedExt.Biology.IBDHaplotypeScoreWanted

/-- **IBD haplotype scores.** Given the finite shared IBD segments inferred from phased genotypes,
with IBD2 regions masked, supply the two scores in `[1/2, 1]`. Both individuals use the same
nonnegative genetic lengths, with positive total, and the same chromosome map to the 22
autosomes, and separate binary haplotype maps. Each score equals `haplotypeScore`: the sum over
chromosomes of the maximum of the two shared haplotype lengths, divided by the total shared
length. The maximum is taken separately on each chromosome because labels are not coordinated
between chromosomes.

For either individual, if the positive-length shared segments occupy one haplotype on each
chromosome, its score is `1`. When both haplotypes contribute positive shared length on some
chromosome, its score is below `1`.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), https://doi.org/10.1093/genetics/iyaf094,
equations (1) and (2), section "Haplotype score classifier". -/
noncomputable def haplotypeScorePair {Segment : Type*} [Fintype Segment]
    (chromosome : Segment → Fin 22) (length : Segment → ℝ)
    (hLength : ∀ s, 0 ≤ length s) (hTotal : 0 < ∑ s, length s)
    (haplotype : Fin 2 → Segment → Fin 2) :
    {score : Fin 2 → Set.Icc (1 / 2 : ℝ) 1 //
      (∀ individual, (score individual : ℝ) =
        haplotypeScore chromosome length (haplotype individual)) ∧
      (∀ individual,
        (∀ c, ∃ k, ∀ s, chromosome s = c → 0 < length s → haplotype individual s = k) →
          (score individual : ℝ) = 1) ∧
      (∀ individual,
        (∃ c, 0 < haplotypeLength chromosome length (haplotype individual) c 0 ∧
          0 < haplotypeLength chromosome length (haplotype individual) c 1) →
          (score individual : ℝ) < 1)} :=
  ⟨fun i => ⟨haplotypeScore chromosome length (haplotype i),
      (haplotypeScore_spec chromosome length hLength hTotal (haplotype i)).1⟩,
    fun _ => rfl,
    fun i h => (haplotypeScore_spec chromosome length hLength hTotal (haplotype i)).2.1.mpr
      fun c => by
        obtain ⟨k, hk⟩ := h c
        have hz (k' : Fin 2) (hk' : k' ≠ k) :
            haplotypeLength chromosome length (haplotype i) c k' = 0 := by
          unfold haplotypeLength
          refine Finset.sum_eq_zero fun s _ => ?_
          split_ifs with hs
          · rcases (hLength s).lt_or_eq with hpos | h0
            · exact absurd (hs.2.symm.trans (hk s hs.1 hpos)) hk'
            · exact h0.symm
          · rfl
        by_cases h0 : k = 0
        · subst h0
          exact Or.inr (hz 1 (by decide))
        · exact Or.inl (hz 0 (Ne.symm h0)),
    fun i h => (haplotypeScore_spec chromosome length hLength hTotal (haplotype i)).2.2.mpr h⟩

end Domains.Biology.StatisticalGenetics.IBDHaplotypeScorePair
