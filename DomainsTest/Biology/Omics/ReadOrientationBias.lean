/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Omics.ReadOrientationBias
import Mathlib.Tactic.NormNum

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

-- Flipping the substitution flips which read end counts, without changing the denominator.
example : foxoGOfReads .gToT [.first, .first, .first, .second] = some (3 / 4) ∧
    foxoGOfReads .cToA [.first, .first, .first, .second] = some (1 / 4) ∧
    foxoGOfReads .cToA [] = none ∧ foxoGOfReads .other [.first] = none := by
  norm_num [foxoGOfReads, foxoG, List.count_cons]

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
