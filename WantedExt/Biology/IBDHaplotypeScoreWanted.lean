/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.IBDHaplotypeScoreWanted

/-- Total genetic length of the shared IBD segments on chromosome `c` and haplotype `k`. The
shared segments, with IBD2 regions masked, form a finite set; each has a chromosome, a genetic
length and a haplotype label 0 or 1 of one individual from phased genotypes. -/
public noncomputable def haplotypeLength {Segment Chromosome : Type*} [Fintype Segment]
    [DecidableEq Chromosome] (chromosome : Segment → Chromosome) (length : Segment → ℝ)
    (haplotype : Segment → Fin 2) (c : Chromosome) (k : Fin 2) : ℝ :=
  ∑ s, if chromosome s = c ∧ haplotype s = k then length s else 0

/-- Length-weighted IBD haplotype score for one individual in a pair: the sum over chromosomes
`c` of the larger of the two haplotype lengths on `c`, divided by the total length of the shared
segments (`0` when that total is `0`). The maximum is taken separately on each chromosome because
haplotype labels are not coordinated across chromosomes. Williams et al. define it for the 22
autosomes as `h_i(ij) = Σ_{c=1}^{22} max[Σ_{s∈S_c} l_s 1(i_s = 0), Σ_{s∈S_c} l_s 1(i_s = 1)] /
Σ_{s∈S} l_s` (equation (2)).
Source: Williams et al., *Genetics* (2025), doi:10.1093/genetics/iyaf094, equations (1) and (2),
section "Haplotype score classifier". -/
public noncomputable def haplotypeScore {Segment Chromosome : Type*} [Fintype Segment]
    [Fintype Chromosome] [DecidableEq Chromosome] (chromosome : Segment → Chromosome)
    (length : Segment → ℝ) (haplotype : Segment → Fin 2) : ℝ :=
  (∑ c, max (haplotypeLength chromosome length haplotype c 0)
    (haplotypeLength chromosome length haplotype c 1)) / ∑ s, length s

/-- **IBD haplotype score and its single-haplotype criterion.** For finitely many shared IBD
segments from phased genotypes with IBD2 masked, nonnegative genetic lengths and positive total
shared length, the score lies in `[1/2, 1]`. It equals `1` exactly when, on every chromosome,
one haplotype's shared length is zero; it is below `1` exactly when some chromosome has positive
shared length on both haplotypes. The positivity hypothesis excludes an undefined normalization.

Under error-free phasing the source expects half-siblings to satisfy the single-haplotype
condition for each member, so both scores are `1`. The younger member of a grandparent–grandchild
or avuncular pair also satisfies it. The older member has score below `1` when both haplotypes
contribute on a chromosome, but has score `1` if each chromosome's shared IBD occupies a single
haplotype. Apply the statement
to the two individuals' separate label maps on the same segments, chromosomes and lengths.

These are deterministic conditions, not a pedigree probability model: relationship classification
and generation orientation are tendencies, not certainties. The source's reported orientation
accuracy above 98% for grandparent–grandchild and avuncular pairs in the Himba, and errors mostly
at near-zero score differences, are empirical observations.

Source: C. M. Williams, B. A. Scelza, S. D. Slack, et al., "A rapid accurate approach to inferring
pedigrees in endogamous populations", *Genetics* (2025), doi:10.1093/genetics/iyaf094. The score
is defined in equations (1) and (2), section "Haplotype score classifier"; the range and the
criterion follow from that definition. -/
public theorem_wanted haplotypeScore_spec {Segment Chromosome : Type*} [Fintype Segment]
    [Fintype Chromosome] [DecidableEq Chromosome] (chromosome : Segment → Chromosome)
    (length : Segment → ℝ) (hLength : ∀ s, 0 ≤ length s) (hTotal : 0 < ∑ s, length s)
    (haplotype : Segment → Fin 2) :
    ((1 / 2 : ℝ) ≤ haplotypeScore chromosome length haplotype ∧
      haplotypeScore chromosome length haplotype ≤ 1) ∧
    (haplotypeScore chromosome length haplotype = 1 ↔
      ∀ c, haplotypeLength chromosome length haplotype c 0 = 0 ∨
        haplotypeLength chromosome length haplotype c 1 = 0) ∧
    (haplotypeScore chromosome length haplotype < 1 ↔
      ∃ c, 0 < haplotypeLength chromosome length haplotype c 0 ∧
        0 < haplotypeLength chromosome length haplotype c 1)

end WantedExt.Biology.IBDHaplotypeScoreWanted
