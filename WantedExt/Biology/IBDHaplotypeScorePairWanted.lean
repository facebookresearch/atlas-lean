/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Order.Interval.Set.Defs
public import WantedExt.Biology.IBDHaplotypeScoreWanted

@[expose] public section

namespace WantedExt.Biology.IBDHaplotypeScorePairWanted

open WantedExt.Biology.IBDHaplotypeScoreWanted

/-!
# IBD haplotype scores for a pair

A bounded score for each member of a pair, reusing the shared-segment score definition.
The single-haplotype and mixed-haplotype consequences describe its relationship interpretation.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094,
equations (1) and (2), section "Haplotype score classifier".
-/

/-- **IBD haplotype scores.** Given the finite shared IBD segments inferred from phased genotypes,
with IBD2 regions masked, supply the two scores in `[1/2, 1]`. Both individuals use the same
nonnegative genetic lengths and chromosome map to the 22 autosomes, and separate binary
haplotype maps. Each score equals the existing `haplotypeScore`: the sum over chromosomes of
the maximum of the two shared haplotype lengths, divided by the total shared length.
The maximum is taken separately on each chromosome because labels are not coordinated between
chromosomes. Positive total length excludes the undefined statistical normalization; the
existing real-valued definition evaluates to zero when total length is zero.

For either individual, if the positive-length shared segments occupy one haplotype on each
chromosome, its score is `1`. With error-free phasing, the single-parent transmission described
in the source gives this condition for both half-siblings and for the younger relative in a
grandparent–grandchild or avuncular pair. The older relative also has score `1` whenever this
condition holds, including transmissions without a crossover in the shared region.
When both haplotypes contribute positive shared length on some chromosome, its score is below
`1`.

These consequences explain the classifier's tendency to distinguish half-siblings and orient
grandparent–grandchild and avuncular pairs. The source's reported orientation accuracy above 98%
in the Himba and errors mostly at near-zero score differences are empirical observations.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), https://doi.org/10.1093/genetics/iyaf094,
equations (1) and (2), section "Haplotype score classifier". -/
def_wanted haplotypeScorePair {Segment : Type*} [Fintype Segment]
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
          (score individual : ℝ) < 1)}

end WantedExt.Biology.IBDHaplotypeScorePairWanted
