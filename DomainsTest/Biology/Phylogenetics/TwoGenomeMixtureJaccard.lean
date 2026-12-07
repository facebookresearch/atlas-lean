/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TwoGenomeMixtureJaccard

/-!
# Tests for a two-genome mixture

Three four-element sets have pairwise overlaps `3,2,2` with triple overlap `2`.
Their observed Jaccard similarity is `3/7`, its transform is `3/5`, and for `k = 1` the
closer mismatch is `1/4`. With the first set as reference instead, the transform is `4/5`.
The model tests use a positive branch length with a nontrivial square root, strict minimization
away from the constituents, and both endpoints of single-genome inversion. For the upper bound,
a `k = 1` example uses the explicit root `u = 1`; a `k = 2` example uses existence on `[h(d), 2/3]`.
-/

@[expose] public section

namespace DomainsTest.Biology.Phylogenetics.TwoGenomeMixtureJaccard

open Domains.Biology.Phylogenetics.TwoGenomeMixtureJaccard

def A : Finset ℕ := {0, 1, 2, 3}
def B : Finset ℕ := {0, 1, 4, 5}
def R : Finset ℕ := {0, 1, 2, 6}

theorem intersection_union_fixture :
    MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R = 3 / 7 := by
  rw [MetaMathlibExt.OrderedJaccard.jaccardIndex, show ((A ∪ B) ∩ R).card = 3 by decide,
    show (A ∪ B ∪ R).card = 7 by decide]
  norm_num

theorem transformed_fixture :
    2 * MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R /
      (1 + MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R) = 3 / 5 := by
  rw [mixture_jaccard_identity A B R (n := 4) (by decide) (by decide) (by decide) (by decide),
    show (A ∩ R).card = 3 by decide, show (B ∩ R).card = 2 by decide,
    show (A ∩ B ∩ R).card = 2 by decide, show (A ∩ B).card = 2 by decide]
  norm_num

theorem closer_fixture :
    1 - (3 / 2 : ℝ) *
      (1 - jaccardDistEstimator 1 (MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) R)) ≤
        1 / 4 := by
  simpa using observed_lower_bound A B R (n := 4) (k := 1) (by decide) (by decide)
    (by decide) (by decide) (by decide) (δ := 1/4) (by constructor <;> norm_num)
    (by rw [show (A ∩ R).card = 3 by decide]; norm_num)

theorem observed_known_fixture :
    jaccardDistEstimator 1 (MetaMathlibExt.OrderedJaccard.jaccardIndex (A ∪ B) A) = 1 / 5 := by
  rw [jaccardDistEstimator, MetaMathlibExt.OrderedJaccard.jaccardIndex,
    show ((A ∪ B) ∩ A).card = 4 by decide, show ((A ∪ B) ∪ A).card = 6 by decide]
  norm_num

-- At d = (3/4) log 3 the mismatch probability is exactly 1/2.
theorem model_known_fixture : mixtureDist 2 0 (3/4 * Real.log 3) (3/4 * Real.log 3) =
    1 - (8 / 11 : ℝ) ^ (1 / 2 : ℝ) := by
  rw [mixtureDist_known, jukesCantorP, show -(4/3) * (3/4 * Real.log 3) = -Real.log 3 by ring,
    Real.exp_neg, Real.exp_log (by norm_num)]
  norm_num

theorem strict_fixture : mixtureDist 2 0 1 1 < mixtureDist 2 (1/2) (1/2) 1 :=
  known_strict_min (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem endpoint_fixture : jaccardDistEstimator 3 0 = 1 ∧ jaccardDistEstimator 3 1 = 0 := by
  constructor <;> apply singleGenome_inversion (by decide) <;> norm_num

-- Coincident constituents at distance (3/4) log 3: z = 1/2, but upperCurve 1 u = 1/2 at u = 1.
theorem upper_root_fixture (d : ℝ) (hd : d = 3 / 4 * Real.log 3) :
    upperCurve 1 1 = (1 - mixtureDist 1 d d 0) ^ 1 ∧ jukesCantorP d ≤ 1 := by
  have hp : jukesCantorP d = 1/2 := by
    rw [hd, jukesCantorP, show -(4/3) * (3/4 * Real.log 3) = -Real.log 3 by ring,
      Real.exp_neg, Real.exp_log (by norm_num)]
    norm_num
  have hzero : jukesCantorP 0 = 0 := by simp [jukesCantorP]
  have hroot : upperCurve 1 1 = (1 - mixtureDist 1 d d 0) ^ 1 := by
    rw [mixture_matching_pow (by decide) (by norm_num) (by linarith)]
    simp only [upperCurve, sharedFraction, add_zero, show (d+d)/2 = d by ring, hp, hzero]
    norm_num
  have hd₀ : 0 ≤ d := jukesCantorP_strictMono.le_iff_le.mp (by rw [hzero, hp]; norm_num)
  -- Since (1 + 1/3)^4 > 3, the tangent bound for exp gives log 3 ≤ 4/3.
  have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1/3 + 1) (Real.add_one_le_exp (1/3)) 4
  rw [← Real.exp_nat_mul] at h
  have he : Real.exp (Real.log 3) ≤ Real.exp (4 * (1/3 : ℝ)) := by
    rw [Real.exp_log (by norm_num)]
    norm_num at h ⊢
    linarith
  exact ⟨hroot, closer_upper_bound (d₁ := d) (d₂ := d) (d₃ := 0) (by decide) hd₀ (by norm_num)
    le_rfl (by linarith) (by linarith) (by linarith [Real.exp_le_exp.mp he]) (by norm_num) hroot⟩

-- A nondegenerate tree with perimeter exactly two tests the k ≥ 2 endpoint.
theorem upper_exists_fixture :
    ∃ u ∈ Set.Icc (jukesCantorP (1/2)) (2/3),
      upperCurve 2 u = (1 - mixtureDist 2 (1/2) (2/3) (5/6)) ^ 2 := by
  simpa using exists_upper_bound (k := 2) (d₁ := 1/2) (d₂ := 2/3) (d₃ := 5/6)
    (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end DomainsTest.Biology.Phylogenetics.TwoGenomeMixtureJaccard
