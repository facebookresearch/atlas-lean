/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SylverCoinageFourPairBounds
import MathlibExt.Combinatorics.SylverFourElement
import Mathlib.RingTheory.Ideal.NatInt

/-! # Checks for Conway's bounds for 4-pairs

The pair `(9, 19)` meets the hypotheses of `sylver_four_pair_bounds`, and `(7, 13)` shows that
the hypothesis `7 < q` cannot be dropped. The P-positions `{4, 19, 9}` and `{4, 13, 7}` are
checked by hand: every legal move has a reply that leaves a P-position from
`isSylverPPosition_four_odd_pair_even`, or leaves `2` and `3` generated.
-/

open MetaMathlibExt

namespace SylverFourPairTest

private theorem shift {S : AddSubmonoid ℕ} (h4 : 4 ∈ S) {u n : ℕ}
    (hu : u ∈ S) (hle : u ≤ n) (hr : u % 4 = n % 4) : n ∈ S := by
  have e : (n / 4 - u / 4) * 4 + u = n := by omega
  rw [← e, ← smul_eq_mul]
  exact add_mem (S.nsmul_mem h4 _) hu

-- `n` lies above the least elements `a`, `b`, `c` of the residue classes `1`, `2`, `3`.
private def above (a b c n : ℕ) : Prop :=
  n % 4 = 0 ∨ (n % 4 = 1 ∧ a ≤ n) ∨ (n % 4 = 2 ∧ b ≤ n) ∨ (n % 4 = 3 ∧ c ≤ n)

private theorem closure_above {M : Set ℕ} {a b c : ℕ} (haa : b ≤ a + a) (hab : c ≤ a + b)
    (hbc : a ≤ b + c) (hcc : b ≤ c + c) (h : ∀ m ∈ M, above a b c m) {n : ℕ}
    (hn : n ∈ AddSubmonoid.closure M) : above a b c n := by
  induction hn using AddSubmonoid.closure_induction with
  | mem m hm => exact h m hm
  | zero => exact .inl rfl
  | add n m _ _ hn hm =>
    unfold above at *
    omega

private theorem p_of_closure_eq {M M' : Set ℕ} (hP : IsSylverPPosition M)
    (heq : AddSubmonoid.closure M = AddSubmonoid.closure M') : IsSylverPPosition M' := by
  refine IsSylverPPosition.rec
    (motive_1 := fun M _ => ∀ M', AddSubmonoid.closure M = AddSubmonoid.closure M' →
      IsSylverPPosition M')
    (motive_2 := fun M _ => ∀ M', AddSubmonoid.closure M = AddSubmonoid.closure M' →
      IsSylverNPosition M') ?_ ?_ ?_ hP M' heq
  · intro M h1 hm ih M' heq
    refine .intro ?_ ?_
    · intro h1'
      exact h1 (Nat.one_mem_closure_iff.mp (heq.symm ▸ AddSubmonoid.subset_closure h1'))
    · intro q hq
      have hqM : q ∈ sylverLegalMoves M := by
        change q ∉ AddSubmonoid.closure M
        rw [heq]
        exact hq
      apply ih q hqM (insert q M')
      simp only [Set.insert_eq, AddSubmonoid.closure_union, heq]
  · intro M h1 M' heq
    exact .one_mem (Nat.one_mem_closure_iff.mp (heq ▸ AddSubmonoid.subset_closure h1))
  · intro M q hq hp ih M' heq
    apply IsSylverNPosition.move (q := q)
    · change q ∉ AddSubmonoid.closure M'
      rw [← heq]
      exact hq
    · apply ih (insert q M')
      simp only [Set.insert_eq, AddSubmonoid.closure_union, heq]

private theorem n_of_closure_eq {M M' : Set ℕ} (hN : IsSylverNPosition M)
    (heq : AddSubmonoid.closure M = AddSubmonoid.closure M') : IsSylverNPosition M' := by
  cases hN with
  | one_mem h =>
    exact .one_mem (Nat.one_mem_closure_iff.mp (heq ▸ AddSubmonoid.subset_closure h))
  | move hq hp =>
    refine .move (fun h => hq (heq ▸ h)) (p_of_closure_eq hp ?_)
    simp only [Set.insert_eq, AddSubmonoid.closure_union, heq]

private theorem two_three {M : Set ℕ} (h1 : 1 ∉ M) (h2 : 2 ∈ AddSubmonoid.closure M)
    (h3 : 3 ∈ AddSubmonoid.closure M) : IsSylverPPosition M := by
  refine .intro h1 fun q hq => ?_
  have gen (n : ℕ) (hn : 2 ≤ n) : n ∈ AddSubmonoid.closure M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases e : n = 2
      · exact e ▸ h2
      by_cases e' : n = 3
      · exact e' ▸ h3
      have k := add_mem (ih (n - 2) (by omega) (by omega)) h2
      rwa [show n - 2 + 2 = n by omega] at k
  have q1 : q = 1 := by
    by_contra ne
    by_cases z : q = 0
    · exact hq (z ▸ zero_mem _)
    exact hq (gen q (by omega))
  exact .one_mem (by simp [q1])

-- A reply `v` to `M` that leaves a position with the closure of a P-position.
private theorem n_of_reply {M M' : Set ℕ} {v : ℕ} (hv : v ∉ AddSubmonoid.closure M)
    (hP : IsSylverPPosition M') (heq : AddSubmonoid.closure M' =
      AddSubmonoid.closure (insert v M)) : IsSylverNPosition M :=
  .move hv (p_of_closure_eq hP heq)

-- The reply `3` to a position that makes `2` generated, or the reply `2` to one that makes `3`
-- generated.
private theorem n_of_two_three {M : Set ℕ} {u v : ℕ} (h1 : 1 ∉ M) (huv : u + v = 5)
    (hu : u = 2 ∨ u = 3) (hv : v ∉ AddSubmonoid.closure (insert u M)) :
    IsSylverNPosition (insert u M) := by
  refine .move hv (two_three ?_ ?_ ?_)
  · simp only [Set.mem_insert_iff, not_or]
    exact ⟨by omega, by omega, h1⟩
  · rcases hu with rfl | rfl
    · exact AddSubmonoid.closure_mono (Set.subset_insert _ _)
        (AddSubmonoid.subset_closure (Set.mem_insert _ _))
    · obtain rfl : v = 2 := by omega
      exact AddSubmonoid.subset_closure (Set.mem_insert _ _)
  · rcases hu with rfl | rfl
    · obtain rfl : v = 3 := by omega
      exact AddSubmonoid.subset_closure (Set.mem_insert _ _)
    · exact AddSubmonoid.closure_mono (Set.subset_insert _ _)
        (AddSubmonoid.subset_closure (Set.mem_insert _ _))

private theorem mem_cl {M : Set ℕ} {n : ℕ} (h : n ∈ M) : n ∈ AddSubmonoid.closure M :=
  AddSubmonoid.subset_closure h

private theorem p_9_11_6 : IsSylverPPosition ({4, 9, 11, 6} : Set ℕ) :=
  (isSylverPPosition_four_odd_pair_even (x := 9) (by decide)).1 (by decide)

private theorem p_7_9_10 : IsSylverPPosition ({4, 7, 9, 10} : Set ℕ) :=
  (isSylverPPosition_four_odd_pair_even (x := 7) (by decide)).2.1 (by decide)

private theorem p_9_15_14 : IsSylverPPosition ({4, 9, 15, 14} : Set ℕ) :=
  (isSylverPPosition_four_odd_pair_even (x := 9) (by decide)).2.2.2 (by decide)

private theorem p_5_7_6 : IsSylverPPosition ({4, 5, 7, 6} : Set ℕ) :=
  (isSylverPPosition_four_odd_pair_even (x := 5) (by decide)).1 (by decide)

-- Two finite generating sets with the same closure.
private theorem cl_eq {A B : Set ℕ} (h1 : A ⊆ AddSubmonoid.closure B)
    (h2 : B ⊆ AddSubmonoid.closure A) : AddSubmonoid.closure A = AddSubmonoid.closure B :=
  le_antisymm (AddSubmonoid.closure_le.mpr h1) (AddSubmonoid.closure_le.mpr h2)

set_option maxHeartbeats 800000 in
-- The case split covers the ten legal moves of `{4, 19, 9}`.
-- `{4, 19, 9}` is a P-position: its legal moves are `1, 2, 3, 5, 6, 7, 10, 11, 14, 15`.
private theorem p_4_19_9 : IsSylverPPosition ({4, 19, 9} : Set ℕ) := by
  refine .intro (by simp) fun u hu => ?_
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 19, 9} : Set ℕ) := mem_cl (by simp)
  have h9 : (9 : ℕ) ∈ AddSubmonoid.closure ({4, 19, 9} : Set ℕ) := mem_cl (by simp)
  have h19 : (19 : ℕ) ∈ AddSubmonoid.closure ({4, 19, 9} : Set ℕ) := mem_cl (by simp)
  have h18 : (18 : ℕ) ∈ AddSubmonoid.closure ({4, 19, 9} : Set ℕ) := add_mem h9 h9
  have cls : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6 ∨ u = 7 ∨ u = 10 ∨ u = 11 ∨ u = 14 ∨
      u = 15 := by
    by_contra hne
    apply hu
    by_cases r0 : u % 4 = 0
    · exact shift h4 (zero_mem _) (Nat.zero_le _) (by omega)
    by_cases r1 : u % 4 = 1
    · exact shift h4 h9 (by omega) (by omega)
    by_cases r2 : u % 4 = 2
    · exact shift h4 h18 (by omega) (by omega)
    · exact shift h4 h19 (by omega) (by omega)
  have one : (1 : ℕ) ∉ ({4, 19, 9} : Set ℕ) := by simp
  rcases cls with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .one_mem (Set.mem_insert _ _)
  · -- Reply `3`: the least elements are now `9`, `2` and `11`.
    refine n_of_two_three one (v := 3) rfl (.inl rfl) fun h => ?_
    have := closure_above (a := 9) (b := 2) (c := 11) (by omega) (by omega) (by omega)
      (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega) h
    unfold above at this
    omega
  · -- Reply `2`: the least elements are now `9`, `6` and `3`.
    refine n_of_two_three one (v := 2) rfl (.inr rfl) fun h => ?_
    have := closure_above (a := 9) (b := 6) (c := 3) (by omega) (by omega) (by omega)
      (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega) h
    unfold above at this
    omega
  · -- `5` leaves the closure of `{4, 5}`, an N-position.
    refine n_of_closure_eq (sylver_four_pair_existsUnique (q := 5) (by decide) (by decide)).1
      (cl_eq ?_ ?_)
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 5} : Set ℕ) := mem_cl (by simp)
      have h5 : (5 : ℕ) ∈ AddSubmonoid.closure ({4, 5} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl
      · exact h5
      · exact h4'
      · exact shift h4' (add_mem (add_mem h5 h5) h5) (by omega) (by omega)
      · exact shift h4' h5 (by omega) (by omega)
  · -- Reply `11` leaves the closure of `{4, 9, 11, 6}`.
    refine n_of_reply (v := 11) (fun h => ?_) p_9_11_6 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 6) (c := 15) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 9, 11, 6} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (11 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `10` leaves the closure of `{4, 7, 9, 10}`.
    refine n_of_reply (v := 10) (fun h => ?_) p_7_9_10 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 14) (c := 7) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 7, 9, 10} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (7 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `7` leaves the closure of `{4, 7, 9, 10}`.
    refine n_of_reply (v := 7) (fun h => ?_) p_7_9_10 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 10) (c := 19) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 7, 9, 10} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (7 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `6` leaves the closure of `{4, 9, 11, 6}`.
    refine n_of_reply (v := 6) (fun h => ?_) p_9_11_6 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 18) (c := 11) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 9, 11, 6} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (11 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `15` leaves the closure of `{4, 9, 15, 14}`.
    refine n_of_reply (v := 15) (fun h => ?_) p_9_15_14 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 14) (c := 19) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 9, 15, 14} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (15 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `14` leaves the closure of `{4, 9, 15, 14}`.
    refine n_of_reply (v := 14) (fun h => ?_) p_9_15_14 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 18) (c := 15) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 9, 15, 14} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (15 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)

set_option maxHeartbeats 800000 in
-- The case split covers the seven legal moves of `{4, 13, 7}`.
-- `{4, 13, 7}` is a P-position: its legal moves are `1, 2, 3, 5, 6, 9, 10`.
private theorem p_4_13_7 : IsSylverPPosition ({4, 13, 7} : Set ℕ) := by
  refine .intro (by simp) fun u hu => ?_
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 13, 7} : Set ℕ) := mem_cl (by simp)
  have h7 : (7 : ℕ) ∈ AddSubmonoid.closure ({4, 13, 7} : Set ℕ) := mem_cl (by simp)
  have h13 : (13 : ℕ) ∈ AddSubmonoid.closure ({4, 13, 7} : Set ℕ) := mem_cl (by simp)
  have h14 : (14 : ℕ) ∈ AddSubmonoid.closure ({4, 13, 7} : Set ℕ) := add_mem h7 h7
  have cls : u = 1 ∨ u = 2 ∨ u = 3 ∨ u = 5 ∨ u = 6 ∨ u = 9 ∨ u = 10 := by
    by_contra hne
    apply hu
    by_cases r0 : u % 4 = 0
    · exact shift h4 (zero_mem _) (Nat.zero_le _) (by omega)
    by_cases r1 : u % 4 = 1
    · exact shift h4 h13 (by omega) (by omega)
    by_cases r2 : u % 4 = 2
    · exact shift h4 h14 (by omega) (by omega)
    · exact shift h4 h7 (by omega) (by omega)
  have one : (1 : ℕ) ∉ ({4, 13, 7} : Set ℕ) := by simp
  rcases cls with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .one_mem (Set.mem_insert _ _)
  · -- Reply `3`: the least elements are now `9`, `2` and `7`.
    refine n_of_two_three one (v := 3) rfl (.inl rfl) fun h => ?_
    have := closure_above (a := 9) (b := 2) (c := 7) (by omega) (by omega) (by omega)
      (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega) h
    unfold above at this
    omega
  · -- Reply `2`: the least elements are now `9`, `6` and `3`.
    refine n_of_two_three one (v := 2) rfl (.inr rfl) fun h => ?_
    have := closure_above (a := 9) (b := 6) (c := 3) (by omega) (by omega) (by omega)
      (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega) h
    unfold above at this
    omega
  · -- Reply `6` leaves the closure of `{4, 5, 7, 6}`.
    refine n_of_reply (v := 6) (fun h => ?_) p_5_7_6 (cl_eq ?_ ?_)
    · have := closure_above (a := 5) (b := 10) (c := 7) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 7, 6} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (5 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `5` leaves the closure of `{4, 5, 7, 6}`.
    refine n_of_reply (v := 5) (fun h => ?_) p_5_7_6 (cl_eq ?_ ?_)
    · have := closure_above (a := 13) (b := 6) (c := 7) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 5, 7, 6} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (5 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `10` leaves the closure of `{4, 7, 9, 10}`.
    refine n_of_reply (v := 10) (fun h => ?_) p_7_9_10 (cl_eq ?_ ?_)
    · have := closure_above (a := 9) (b := 14) (c := 7) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 7, 9, 10} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (9 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)
  · -- Reply `9` leaves the closure of `{4, 7, 9, 10}`.
    refine n_of_reply (v := 9) (fun h => ?_) p_7_9_10 (cl_eq ?_ ?_)
    · have := closure_above (a := 13) (b := 10) (c := 7) (by omega) (by omega) (by omega)
        (by omega) (by simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; unfold above; omega)
        h
      unfold above at this
      omega
    · intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl <;> exact mem_cl (by simp)
    · have h4' : (4 : ℕ) ∈ AddSubmonoid.closure ({4, 7, 9, 10} : Set ℕ) := mem_cl (by simp)
      intro n hn
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
      rcases hn with rfl | rfl | rfl | rfl | rfl
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact mem_cl (by simp)
      · exact shift h4' (mem_cl (by simp) : (9 : ℕ) ∈ _) (by omega) (by omega)
      · exact mem_cl (by simp)

private theorem n_four (x : ℕ) (hx : 3 < x) (hxo : Odd x) : IsSylverNPosition ({4, x} : Set ℕ) :=
  (sylver_four_pair_existsUnique hx hxo).1

-- `(9, 19)` meets every hypothesis, so the bounds `18 < 19 < 27` follow from the theorem.
example : 2 * 9 < 19 ∧ 19 < 3 * 9 :=
  sylver_four_pair_bounds (by decide) (by decide) (by decide) (by decide)
    (n_four 19 (by decide) (by decide)) p_4_19_9

-- `19` is the unique odd partner of `9`.
example {x : ℕ} (hx : Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, x, 9}) :
    x = 19 := by
  obtain ⟨z, _, hz⟩ := existsUnique_sylver_four_odd_partner (by decide : 3 < 9) (by decide)
  exact (hz x hx).trans (hz 19 ⟨by decide, n_four 19 (by decide) (by decide), p_4_19_9⟩).symm

-- The hypothesis `7 < q` cannot be dropped: `(7, 13)` meets the others, but `13 < 2 * 7`.
example : Odd 7 ∧ Odd 13 ∧ 7 < 13 ∧ IsSylverNPosition ({4, 13} : Set ℕ) ∧
    IsSylverPPosition ({4, 13, 7} : Set ℕ) ∧ ¬ 2 * 7 < 13 :=
  ⟨by decide, by decide, by decide, n_four 13 (by decide) (by decide), p_4_13_7, by decide⟩

-- For `q = 9`, the odd `x` with `9 < x < 18` in the class of the partner give no P-position.
example : ¬ IsSylverPPosition ({4, 11, 9} : Set ℕ) ∧ ¬ IsSylverPPosition ({4, 15, 9} : Set ℕ) :=
  ⟨fun h => absurd (sylver_four_pair_bounds (by decide) (by decide) (by decide) (by decide)
      (n_four 11 (by decide) (by decide)) h).1 (by decide),
    fun h => absurd (sylver_four_pair_bounds (by decide) (by decide) (by decide) (by decide)
      (n_four 15 (by decide) (by decide)) h).1 (by decide)⟩

end SylverFourPairTest
