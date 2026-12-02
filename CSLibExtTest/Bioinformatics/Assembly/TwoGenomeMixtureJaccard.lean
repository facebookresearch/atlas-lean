/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Assembly.TwoGenomeMixtureJaccard

/-!
# Tests for a two-genome mixture

Three four-element sets have pairwise overlaps `3,2,2` with triple overlap `2`.
Their observed Jaccard similarity is `3/7`, its transform is `3/5`, and for `k = 1` the
closer mismatch is `1/4`. With the first set as reference instead, the transform is `4/5`.
The model tests use a positive branch length with a nontrivial square root, strict minimization
away from the constituents, both endpoints of single-genome inversion, and a boundary case
where the root of the upper-bound equation is greater than `1/2`.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.TwoGenomeMixtureJaccard

private def A : Finset ℕ := {0, 1, 2, 3}
private def B : Finset ℕ := {0, 1, 4, 5}
private def R : Finset ℕ := {0, 1, 2, 6}

private theorem intersection_union_fixture : jaccardIndex (A ∪ B) R = 3 / 7 := by
  rw [jaccardIndex, show ((A ∪ B) ∩ R).card = 3 by decide, show (A ∪ B ∪ R).card = 7 by decide]
  norm_num

private theorem transformed_fixture :
    2 * jaccardIndex (A ∪ B) R / (1 + jaccardIndex (A ∪ B) R) = 3 / 5 := by
  rw [mixture_jaccard_identity A B R (n := 4) (by decide) (by decide) (by decide) (by decide),
    show (A ∩ R).card = 3 by decide, show (B ∩ R).card = 2 by decide,
    show (A ∩ B ∩ R).card = 2 by decide, show (A ∩ B).card = 2 by decide]
  norm_num

private theorem closer_fixture :
    1 - (3 / 2 : ℝ) * (1 - jaccardDistEstimator 1 (jaccardIndex (A ∪ B) R)) ≤ 1 / 4 := by
  simpa using observed_lower_bound A B R (n := 4) (k := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (δ := 1/4) (by constructor <;> norm_num)
    (by rw [show (A ∩ R).card = 3 by decide]; norm_num)

private theorem observed_known_fixture :
    jaccardDistEstimator 1 (jaccardIndex (A ∪ B) A) = 1 / 5 := by
  rw [jaccardDistEstimator, jaccardIndex, show ((A ∪ B) ∩ A).card = 4 by decide,
    show ((A ∪ B) ∪ A).card = 6 by decide]
  norm_num

-- At d = (3/4) log 3 the mismatch probability is exactly 1/2.
private theorem model_known_fixture : mixtureDist 2 0 (3/4 * Real.log 3) (3/4 * Real.log 3) =
    1 - (8 / 11 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [mixtureDist_known, jukesCantorP, show -(4/3) * (3/4 * Real.log 3) = -Real.log 3 by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

private theorem strict_fixture : mixtureDist 2 0 1 1 < mixtureDist 2 (1/2) (1/2) 1 :=
  known_strict_min (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private theorem endpoint_fixture : jaccardDistEstimator 3 0 = 1 ∧ jaccardDistEstimator 3 1 = 0 := by
  constructor <;> apply singleGenome_inversion (by decide) <;> norm_num

-- Coincident constituents at distance (3/4) log 3: z = 1/2, but upperCurve 1 u = 1/2 at u = 1.
private theorem upper_root_fixture (d : ℝ) (hd : d = 3/4 * Real.log 3) :
    upperCurve 1 1 = (1 - mixtureDist 1 d d 0) ^ 1 ∧ jukesCantorP d ≤ 1 := by
  have hp : jukesCantorP d = 1/2 := by
    rw [hd, jukesCantorP, show -(4/3) * (3/4 * Real.log 3) = -Real.log 3 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hzero : jukesCantorP 0 = 0 := by simp [jukesCantorP]
  constructor
  · rw [mixture_matching_pow (by decide) (by norm_num) (by linarith)]
    simp only [upperCurve, sharedFraction, add_zero, show (d+d)/2 = d by ring, hp, hzero]
    norm_num
  · linarith

end Cslib.Bioinformatics.Assembly.TwoGenomeMixtureJaccard
