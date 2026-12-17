/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.PACLearning.NatarajanSum

import Mathlib.Data.Fintype.Pi

/-!
# Tests for the binomial-sum form of Natarajan's lemma

Checks `card_le_sum_choose_of_nDimLE` and `natarajan_lemma_sum` on small cases: the three
labelings of one point by three labels, the four binary labelings of two points, which attain
the bound, a sample whose three points coincide, the polynomial refinement for three labels,
and `#print axioms` probes.
-/

namespace CSLibExtTest.MachineLearning.PACLearning.NatarajanSum

open Cslib.MachineLearning.PACLearning

/-- On one point there is no set of two points, so every class has Natarajan dimension at most
one there. -/
theorem nDimLE_one_of_fin_one {β : Type*} (C : ConceptClass (Fin 1) β) : NDimLE C 1 := by
  intro s hs
  have := s.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- On two points there is no set of three points, so every class has Natarajan dimension at
most two there. -/
theorem nDimLE_two_of_fin_two {β : Type*} (C : ConceptClass (Fin 2) β) : NDimLE C 2 := by
  intro s hs
  have := s.card_le_univ
  simp only [Fintype.card_fin] at this
  omega

/-- The three labelings of one point by three labels: the bound is `1 + 1 · 3 = 4`. -/
theorem card_labelings_fin_one_fin_three_le :
    (Finset.univ : Finset (Fin 1 → Fin 3)).card ≤ 4 :=
  (card_le_sum_choose_of_nDimLE _ 1 (nDimLE_one_of_fin_one _)).trans
    (by simp [Finset.sum_range_succ])

/-- The bound for binary labelings of two points at dimension two is `1 + 2 + 1 = 4`, the
number of all such labelings, so the bound is attained. -/
theorem card_labelings_fin_two_bool_eq_bound :
    (Finset.univ : Finset (Fin 2 → Bool)).card =
      ∑ i ∈ Finset.range (2 + 1), Nat.choose 2 i * (Fintype.card Bool).choose 2 ^ i := by
  simp [Finset.sum_range_succ]

/-- All binary functions on two points, sampled at both points: at most `4` labelings. -/
theorem ncard_labelings_fin_two_bool_le :
    ((fun c : Fin 2 → Bool => fun i : Fin 2 => c (id i)) '' Set.univ).ncard ≤ 4 :=
  (natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) Bool) 2
    (nDimLE_two_of_fin_two _) 2 id).1.trans (by simp [Finset.sum_range_succ])

/-- A sample of three coinciding points: the bound for the binary class of dimension at most
two is `1 + 3 + 3 = 7`, although only two labelings occur. -/
theorem ncard_labelings_repeated_sample_le :
    ((fun c : Fin 2 → Bool => fun i : Fin 3 => c ((fun _ => 0) i)) '' Set.univ).ncard ≤ 7 :=
  (natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) Bool) 2
    (nDimLE_two_of_fin_two _) 3 fun _ => 0).1.trans (by simp [Finset.sum_range_succ])

/-- For three labels and two sample points at dimension two, the sum `1 + 2 · 3 + 9 = 16` is
at most `(1 + 2 + 1) · 3 ^ 4`. -/
theorem natarajan_lemma_sum_fin_three_refinement :
    ∑ i ∈ Finset.range (2 + 1), Nat.choose 2 i * (Fintype.card (Fin 3)).choose 2 ^ i ≤
      (∑ i ∈ Finset.range (2 + 1), Nat.choose 2 i) * Fintype.card (Fin 3) ^ (2 * 2) :=
  ((natarajan_lemma_sum (Set.univ : ConceptClass (Fin 2) (Fin 3)) 2
    (nDimLE_two_of_fin_two _) 2 id).2.1 (by simp)).1

end CSLibExtTest.MachineLearning.PACLearning.NatarajanSum

#print axioms Cslib.MachineLearning.PACLearning.card_le_sum_choose_of_nDimLE
#print axioms Cslib.MachineLearning.PACLearning.natarajan_lemma_sum
