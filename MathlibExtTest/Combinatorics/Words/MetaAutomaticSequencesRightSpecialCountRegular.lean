/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Words.MetaAutomaticSequencesRightSpecialCountRegular
import MathlibExt.Combinatorics.Words.MetaAutomaticOneDFAO

/-!
# Tests for right-special counts of automatic words

The word with a single `1` at position one has a nonzero right-special count at length one
and zero at length two. Its bounded count sequence is automatic. The regularity conclusion
also applies to the nonperiodic word `metaAutomaticOne`.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Lemma 28 (`jis-2026-26.4.1-lem-28`).
-/

namespace MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesRightSpecialCountRegular

open MetaMathlibExt

private def singleOne (n : ℕ) : Bool := decide (n = 1)

private theorem singleOne_automatic : IsKAutomaticSequence 2 singleOne := by
  classical
  apply (isKAutomatic_iff_isKAutomaticSequence 2 singleOne).mp
  refine ⟨by decide, Set.Finite.to_subtype ?_⟩
  apply (Set.toFinite {singleOne, fun n => decide (n = 0), fun _ => false}).subset
  rintro g ⟨e, r, hr, rfl⟩
  cases e with
  | zero =>
    have hr' : r = 0 := by simpa using hr
    left
    simp [hr']
  | succ e =>
    have hb : 2 ≤ 2 ^ (e + 1) := by
      rw [pow_succ]
      have := Nat.one_le_pow e 2 (by decide)
      omega
    by_cases h : r = 1
    · right
      left
      subst r
      funext n
      simp [singleOne]
    · right
      right
      funext n
      have hne : 2 ^ (e + 1) * n + r ≠ 1 := by
        intro he
        by_cases hn : n = 0
        · simp only [hn, Nat.mul_zero, Nat.zero_add] at he
          exact h he
        · have hn' : 1 ≤ n := by omega
          nlinarith
      simp [singleOne, hne]

private theorem singleOne_count_bound (n : ℕ) :
    (rightSpecialFactors singleOne n).ncard ≤ 1 := by
  classical
  have hsubset : rightSpecialFactors singleOne n ⊆ {fun _ => false} := by
    intro u hu
    obtain ⟨p, hp⟩ := hu true
    have hend : p + n = 1 := by
      simpa [singleOne] using congrFun hp (Fin.last n)
    apply Set.mem_singleton_iff.mpr
    funext t
    have ht : p + t.val ≠ 1 := by omega
    simpa [singleOne, ht] using (congrFun hp t.castSucc).symm
  exact (Set.ncard_le_ncard hsubset).trans (by simp)

example : IsKRegularSequence 4
    (fun n => ((rightSpecialFactors metaAutomaticOne n).ncard : ℤ)) :=
  (rightSpecial_count_regular 4 metaAutomaticOne metaAutomaticOne_dfao.1).1

example : IsKRegularSequence 2
    (fun n => ((rightSpecialFactors singleOne n).ncard : ℤ)) :=
  (rightSpecial_count_regular 2 singleOne singleOne_automatic).1

example : IsKAutomaticSequence 2
    (fun n => Fin.ofNat 2 (rightSpecialFactors singleOne n).ncard) :=
  (rightSpecial_count_regular 2 singleOne singleOne_automatic).2 1 singleOne_count_bound

example : (rightSpecialFactors singleOne 1).ncard = 1 ∧
    (rightSpecialFactors singleOne 2).ncard = 0 := by
  have hpos : 0 < (rightSpecialFactors singleOne 1).ncard := by
    apply (Set.ncard_pos (Set.toFinite _)).mpr
    refine ⟨fun _ => false, ?_⟩
    intro b
    cases b
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  have hempty : rightSpecialFactors singleOne 2 = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨p, hp⟩ := hu true
    have hend : p + 2 = 1 := by
      simpa only [InfiniteWord.factor_apply, Fin.val_last, Fin.snoc_last, singleOne,
        decide_eq_true_eq] using congrFun hp (Fin.last 2)
    omega
  exact ⟨by have := singleOne_count_bound 1; omega, by rw [hempty, Set.ncard_empty]⟩

end MathlibExtTest.Combinatorics.Words.MetaAutomaticSequencesRightSpecialCountRegular
