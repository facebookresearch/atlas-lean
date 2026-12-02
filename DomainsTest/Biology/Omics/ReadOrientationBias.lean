/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ReadOrientationBias

/-! # Tests for oxidative-damage orientation statistics

The exact examples distinguish alternate support from sample depth, signed subtraction from
truncated subtraction, base ten from base `e`, and passing above the fitted line from failing on
it. The probabilities are for independent, equiprobable orientations, not empirical frequencies.
-/

open Domains.Biology.Omics.ReadOrientationBias MeasureTheory ProbabilityTheory

namespace DomainsTest.Biology.Omics.ReadOrientationBias

example : foxoG 0 0 = none ∧ foxoG 4 5 = none := by norm_num [foxoG]

example : foxoG 4 0 = some 0 ∧ foxoG 4 3 = some (3 / 4) ∧ foxoG 4 4 = some 1 := by
  norm_num [foxoG]

-- Each singleton tests one row of the end/strand table in both reference substitutions.
private abbrev firstF : ReadEnd × AlignmentStrand := (.first, .forward)
private abbrev firstR : ReadEnd × AlignmentStrand := (.first, .reverse)
private abbrev secondF : ReadEnd × AlignmentStrand := (.second, .forward)
private abbrev secondR : ReadEnd × AlignmentStrand := (.second, .reverse)

example : foxoGOfReads .gToT [firstF] = some 1 ∧ foxoGOfReads .cToA [firstF] = some 0 ∧
    foxoGOfReads .gToT [firstR] = some 0 ∧ foxoGOfReads .cToA [firstR] = some 1 ∧
    foxoGOfReads .gToT [secondF] = some 0 ∧ foxoGOfReads .cToA [secondF] = some 1 ∧
    foxoGOfReads .gToT [secondR] = some 1 ∧ foxoGOfReads .cToA [secondR] = some 0 := by
  norm_num [foxoGOfReads, foxoG, List.countP_cons, ReadEnd.isF1R2]

-- Balanced read ends need not be balanced orientations. At LOD 10 the all-F1R2 G→T call fails;
-- a G→T call supported by two reverse-aligned first reads passes at that same LOD.
example : foxoGOfReads .gToT [firstF, firstF, secondR, secondR] = some 1 ∧
    ¬ PassesOxoGFilter .gToT 1 10 ∧ foxoGOfReads .gToT [firstR, firstR] = some 0 ∧
    PassesOxoGFilter .gToT 0 10 := by
  norm_num [foxoGOfReads, foxoG, List.countP_cons, ReadEnd.isF1R2, PassesOxoGFilter]

-- Three F2R1 reads and one F1R2 read give complementary fractions on the same support.
example : foxoGOfReads .cToA [firstR, secondF, secondF, firstF] = some (3 / 4) ∧
    foxoGOfReads .gToT [firstR, secondF, secondF, firstF] = some (1 / 4) ∧
    foxoGOfReads .cToA [] = none ∧ foxoGOfReads .gToT [] = none ∧
    foxoGOfReads .other [firstF] = none := by
  norm_num [foxoGOfReads, foxoG, List.countP_cons, ReadEnd.isF1R2]

-- Same FoxoG, different evidence: at 3/4 the line is exactly 15. An untargeted call bypasses it.
example : ¬ PassesOxoGFilter .cToA (3 / 4) 14 ∧ ¬ PassesOxoGFilter .cToA (3 / 4) 15 ∧
    PassesOxoGFilter .cToA (3 / 4) 16 ∧ PassesOxoGFilter .other (3 / 4) 14 := by
  norm_num [PassesOxoGFilter]

-- With the same LOD, a balanced call passes but a fully biased one fails.
example : PassesOxoGFilter .gToT (1 / 2) 20 ∧ ¬ PassesOxoGFilter .gToT 1 20 := by
  norm_num [PassesOxoGFilter]

-- The excess is 10, not 11 or 12; all 10 000 eligible bases contribute to depth.
example : artifactRate 11 1 10000 = 1 / 1000 ∧ artifactRate 1 11 10000 = -(1 / 1000) := by
  norm_num [artifactRate]

-- The real-valued function is totalized, but the count-level score rejects nonpositive excess.
example (r : ℝ) : artQ 0 = 0 ∧ artQ (-r) = artQ r := by
  simp [artQ, Real.logb_neg_eq_logb]

example : sampleArtQ 0 0 0 = none ∧ sampleArtQ 4 4 1000 = none ∧
    sampleArtQ 3 4 1000 = none ∧ sampleArtQ 8 3 10 = none := by
  norm_num [sampleArtQ]

example : sampleArtQ 11 1 10000 = some 30 := by
  have h := artQ_inv_pow_ten 3
  norm_num at h
  norm_num [sampleArtQ, artifactRate]
  exact h

example : sampleArtQ 2 1 10000 = some 40 := by
  have h := artQ_inv_pow_ten 4
  norm_num at h
  norm_num [sampleArtQ, artifactRate]
  exact h

-- Exactly one excess error per thousand does not meet the paper's strict “unaffected” cutoff.
example : ¬ (∃ q, sampleArtQ 11 1 10000 = some q ∧ 30 < q) ∧
    (∃ q, sampleArtQ 11 1 10001 = some q ∧ 30 < q) := by
  rw [sampleArtQ_gt_thirty_iff (by decide) (by decide),
    sampleArtQ_gt_thirty_iff (by decide) (by decide)]
  decide

-- Even a true variant can have all reads in one orientation: with one read the chance is 1/2,
-- with four it is 1/16. The interior masses at 1 and 3 are both 1/4.
example : (nullCountLaw 1).real {1} = 1 / 2 ∧ (nullCountLaw 4).real {4} = 1 / 16 ∧
    (nullCountLaw 4).real {1} = 1 / 4 ∧ (nullCountLaw 4).real {3} = 1 / 4 ∧
    (nullCountLaw 4).real {2} = 3 / 8 ∧ (nullCountLaw 4).real {5} = 0 := by
  norm_num [nullCountLaw_mass, Nat.choose]

example : (nullCountLaw 0).real {0} = 1 ∧ (nullCountLaw 0).real {1} = 0 := by
  norm_num [nullCountLaw_mass, Nat.choose]

-- One actual probability space and count realize all the moment hypotheses.
example : (∫ k : ℕ, (k : ℝ) ∂nullCountLaw 4) = 2 ∧
    Var[fun k : ℕ => (k : ℝ); nullCountLaw 4] = 1 ∧
    (∫ k, (foxoG 4 k).getD 0 ∂nullCountLaw 4) = 1 / 2 ∧
    Var[fun k => (foxoG 4 k).getD 0; nullCountLaw 4] = 1 / 16 := by
  have h : HasLaw id (nullCountLaw 4) (nullCountLaw 4) := HasLaw.id
  refine ⟨?_, ?_, foxoG_mean (by decide) h, ?_⟩
  · convert nullCount_mean h using 1 <;> norm_num
  · convert nullCount_variance h using 1 <;> norm_num
  · convert foxoG_variance (by decide) h using 1 <;> norm_num

end DomainsTest.Biology.Omics.ReadOrientationBias
