/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Combinatorics.ShortestCommonSupersequence

@[expose] public section

namespace CSLibExtTest.ShortestCommonSupersequence

open Cslib.Combinatorics.ShortestCommonSupersequence

-- The empty set of words, and the set holding only the empty word, need no letter.
example : shortestCommonSupersequenceLength (∅ : Set (List Bool)) = 0 := by simp

example : shortestCommonSupersequenceLength ({[]} : Set (List Bool)) = 0 := by simp

-- A single word is its own shortest common supersequence.
example : shortestCommonSupersequenceLength ({[1, 2, 3]} : Set (List ℕ)) = 3 := by simp

-- A word and one of its subsequences need no more letters than the longer word.
example : shortestCommonSupersequenceLength ({[1, 2, 3], [1, 3]} : Set (List ℕ)) = 3 := by
  refine le_antisymm (shortestCommonSupersequenceLength_le (R := [1, 2, 3]) ?_) ?_
  · rintro S (rfl | rfl)
    · exact List.Sublist.refl _
    · exact List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))
  · exact length_le_shortestCommonSupersequenceLength (S := [1, 2, 3]) (Set.toFinite _)
      (Or.inl rfl)

-- `tf` and `ft` share no common supersequence of length two, and `tft` covers both.
example :
    shortestCommonSupersequenceLength ({[true, false], [false, true]} : Set (List Bool)) = 3 := by
  refine le_antisymm (shortestCommonSupersequenceLength_le (R := [true, false, true]) ?_) ?_
  · rintro S (rfl | rfl)
    · exact List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.nil_sublist _))
    · exact List.Sublist.cons _ (List.Sublist.cons_cons _ (List.Sublist.cons_cons _
        (List.nil_sublist _)))
  · obtain ⟨R, hR, hsub⟩ := exists_length_eq_shortestCommonSupersequenceLength
      (B := ({[true, false], [false, true]} : Set (List Bool))) (Set.toFinite _)
    have h₁ := hsub _ (Or.inl rfl)
    have h₂ := hsub _ (Or.inr rfl)
    by_contra hlt
    have hlen : R.length = 2 := by
      have := h₁.length_le
      simp only [List.length_cons, List.length_nil] at this
      omega
    have e₁ := h₁.eq_of_length (by simp [hlen])
    have e₂ := h₂.eq_of_length (by simp [hlen])
    exact absurd (e₁.trans e₂.symm) (by decide)

-- An infinite set of words has no common supersequence, and the value is then `0`.
example : shortestCommonSupersequenceLength (Set.univ : Set (List Bool)) = 0 :=
  shortestCommonSupersequenceLength_of_infinite Set.infinite_univ

-- Adding a word never shortens the shortest common supersequence.
example : shortestCommonSupersequenceLength ({[true, false]} : Set (List Bool)) ≤
    shortestCommonSupersequenceLength ({[true, false], [false, true]} : Set (List Bool)) :=
  shortestCommonSupersequenceLength_mono (Set.singleton_subset_iff.2 (Or.inl rfl))
    (Set.toFinite _)

end CSLibExtTest.ShortestCommonSupersequence
