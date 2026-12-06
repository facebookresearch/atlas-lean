/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SylverCoinage

/-!
# Four families of P-positions in Sylver Coinage

After 4 has been played, a generated submonoid is determined by its least representatives
in the three nonzero residue classes. We use these thresholds to follow the game while its
even threshold is 6, 10 or 14. Playing 1 loses; playing 2 or 3 permits the opposite reply.

The residue-board strategy follows Eaton and Herzinger, *A Further Investigation of Positions
in Sylver Coinage for Which Four Has Been Chosen*, INTEGERS 23 (2023), G2, Sections 3–4.
-/

namespace MetaMathlibExt
namespace SylverCoinage

private def above (a b c n : ℕ) : Prop :=
  (n % 4 = 1 → a ≤ n) ∧ (n % 4 = 2 → b ≤ n) ∧ (n % 4 = 3 → c ≤ n)

private structure Valid (a b c : ℕ) : Prop where
  ra : a % 4 = 1
  rb : b % 4 = 2
  rc : c % 4 = 3
  aa : b ≤ a + a
  ab : c ≤ a + b
  bc : a ≤ b + c
  cc : b ≤ c + c

private def Board (M : Set ℕ) (a b c : ℕ) : Prop :=
  ∀ n, n ∈ AddSubmonoid.closure M ↔ above a b c n

private theorem above_add {a b c n m : ℕ} (v : Valid a b c)
    (hn : above a b c n) (hm : above a b c m) : above a b c (n + m) := by
  rcases v with ⟨_, _, _, haa, hab, hbc, hcc⟩
  unfold above at *
  rw [Nat.add_mod]
  have cn : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
  have cm : m % 4 = 0 ∨ m % 4 = 1 ∨ m % 4 = 2 ∨ m % 4 = 3 := by omega
  rcases cn with h | h | h | h <;> rcases cm with k | k | k | k <;> omega

private theorem shift {S : AddSubmonoid ℕ} (h4 : 4 ∈ S) {u n : ℕ}
    (hu : u ∈ S) (hle : u ≤ n) (hr : u % 4 = n % 4) : n ∈ S := by
  have e : (n / 4 - u / 4) * 4 + u = n := by omega
  rw [← e, ← smul_eq_mul]
  exact add_mem (S.nsmul_mem h4 _) hu

private theorem board_of {M : Set ℕ} {a b c : ℕ} (v : Valid a b c)
    (hm : ∀ n ∈ M, above a b c n) (h4 : 4 ∈ AddSubmonoid.closure M)
    (ha : a ∈ AddSubmonoid.closure M) (hb : b ∈ AddSubmonoid.closure M)
    (hc : c ∈ AddSubmonoid.closure M) : Board M a b c := by
  intro n
  constructor
  · intro hn
    induction hn using AddSubmonoid.closure_induction with
    | mem n hn => exact hm n hn
    | zero => simp [above]
    | add n m _ _ hn hm => exact above_add v hn hm
  · rintro ⟨h1, h2, h3⟩
    by_cases r1 : n % 4 = 1
    · exact shift h4 ha (h1 r1) (v.ra.trans r1.symm)
    by_cases r2 : n % 4 = 2
    · exact shift h4 hb (h2 r2) (v.rb.trans r2.symm)
    by_cases r3 : n % 4 = 3
    · exact shift h4 hc (h3 r3) (v.rc.trans r3.symm)
    exact shift h4 (zero_mem _) (Nat.zero_le _) (by omega)

private theorem board_insert {M : Set ℕ} {a b c q A B C : ℕ} (old : Board M a b c)
    (v : Valid A B C) (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hq : above A B C q)
    (hA : A ∈ AddSubmonoid.closure (insert q M)) (hB : B ∈ AddSubmonoid.closure (insert q M))
    (hC : C ∈ AddSubmonoid.closure (insert q M)) : Board (insert q M) A B C := by
  apply board_of v _ _ hA hB hC
  · intro n hn
    rcases Set.mem_insert_iff.mp hn with rfl | hn
    · exact hq
    · obtain ⟨h1, h2, h3⟩ := (old n).mp (AddSubmonoid.subset_closure hn)
      exact ⟨fun e => ha.trans (h1 e), fun e => hb.trans (h2 e), fun e => hc.trans (h3 e)⟩
  · exact AddSubmonoid.closure_mono (Set.subset_insert _ _) ((old 4).mpr (by simp [above]))

private theorem old_mem {M : Set ℕ} {a b c q : ℕ} (v : Valid a b c) (h : Board M a b c) :
    a ∈ AddSubmonoid.closure (insert q M) ∧ b ∈ AddSubmonoid.closure (insert q M) ∧
    c ∈ AddSubmonoid.closure (insert q M) := by
  rcases v with ⟨ra, rb, rc, _⟩
  have incl := AddSubmonoid.closure_mono (Set.subset_insert q M)
  exact ⟨incl ((h a).mpr (by simp [above, ra])), incl ((h b).mpr (by simp [above, rb])),
    incl ((h c).mpr (by simp [above, rc]))⟩

private theorem min_mem' {S : AddSubmonoid ℕ} {u v : ℕ} (hu : u ∈ S) (hv : v ∈ S) :
    min u v ∈ S := by
  rcases le_total u v with h | h
  · simpa only [min_eq_left h] using hu
  · simpa only [min_eq_right h] using hv

private theorem play_one {M : Set ℕ} {a b c q : ℕ} (v : Valid a b c) (h : Board M a b c)
    (rq : q % 4 = 1) (lt : q < a) :
    Valid q (min b (2 * q)) (min c (min (q + b) (3 * q))) ∧
    Board (insert q M) q (min b (2 * q)) (min c (min (q + b) (3 * q))) := by
  obtain ⟨_, mb, mc⟩ := old_mem (q := q) v h
  have mq : q ∈ AddSubmonoid.closure (insert q M) := AddSubmonoid.subset_closure (Set.mem_insert ..)
  have mq2 : 2 * q ∈ AddSubmonoid.closure (insert q M) := by simpa [two_mul] using add_mem mq mq
  have mq3 : 3 * q ∈ AddSubmonoid.closure (insert q M) := by
    simpa only [show 3 * q = 2 * q + q by omega] using add_mem mq2 mq
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  constructor <;> try exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  apply board_insert h ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    (by omega) (by omega) (by omega) (by simp [above, rq]) mq (min_mem' mb mq2)
    (min_mem' mc (min_mem' (add_mem mq mb) mq3))

private theorem play_three {M : Set ℕ} {a b c q : ℕ} (v : Valid a b c) (h : Board M a b c)
    (rq : q % 4 = 3) (lt : q < c) :
    Valid (min a (min (q + b) (3 * q))) (min b (2 * q)) q ∧
    Board (insert q M) (min a (min (q + b) (3 * q))) (min b (2 * q)) q := by
  obtain ⟨ma, mb, _⟩ := old_mem (q := q) v h
  have mq : q ∈ AddSubmonoid.closure (insert q M) := AddSubmonoid.subset_closure (Set.mem_insert ..)
  have mq2 : 2 * q ∈ AddSubmonoid.closure (insert q M) := by simpa [two_mul] using add_mem mq mq
  have mq3 : 3 * q ∈ AddSubmonoid.closure (insert q M) := by
    simpa only [show 3 * q = 2 * q + q by omega] using add_mem mq2 mq
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  constructor <;> try exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  apply board_insert h ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    (by omega) (by omega) (by omega) (by simp [above, rq])
    (min_mem' ma (min_mem' (add_mem mq mb) mq3)) (min_mem' mb mq2) mq

private theorem play_two {M : Set ℕ} {a b c q : ℕ} (v : Valid a b c) (h : Board M a b c)
    (rq : q % 4 = 2) (lt : q < b) :
    Valid (min a (q + c)) q (min c (q + a)) ∧
    Board (insert q M) (min a (q + c)) q (min c (q + a)) := by
  obtain ⟨ma, _, mc⟩ := old_mem (q := q) v h
  have mq : q ∈ AddSubmonoid.closure (insert q M) := AddSubmonoid.subset_closure (Set.mem_insert ..)
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  constructor <;> try exact ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
  apply board_insert h ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩
    (by omega) (by omega) (by omega) (by simp [above, rq])
    (min_mem' ma (add_mem mq mc)) mq (min_mem' mc (add_mem mq ma))

-- The exceptional board with thresholds (13, 14, 7) replaces (13, 14, 11).
private def pattern (a b c : ℕ) : Prop :=
  (b = 6 ∧ c = a + 2) ∨ (b = 10 ∧ a % 8 = 5 ∧ c = a + 6) ∨
  (b = 10 ∧ a % 8 = 1 ∧ a = c + 2) ∨ (b = 14 ∧ a % 8 = 1 ∧ c = a + 6) ∨
  (b = 14 ∧ a % 8 = 5 ∧ 21 ≤ a ∧ a = c + 2) ∨ (a = 13 ∧ b = 14 ∧ c = 7)

private theorem valid_pattern {a b c : ℕ} (ra : a % 4 = 1) (rc : c % 4 = 3)
    (ha : 5 ≤ a) (hc : 7 ≤ c) (p : pattern a b c) : Valid a b c := by
  unfold pattern at p
  constructor <;> omega

private theorem unpaired_one {a b c q : ℕ} (v : Valid a b c) (p : pattern a b c)
    (rq : q % 4 = 1) (lower : 5 ≤ q) (lt : q < a) :
    ¬ pattern q (min b (2 * q)) (min c (min (q + b) (3 * q))) := by
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  unfold pattern at *
  rcases p with p | p | p | p | p | p <;> omega

private theorem unpaired_three {a b c q : ℕ} (v : Valid a b c) (p : pattern a b c)
    (rq : q % 4 = 3) (lower : 7 ≤ q) (lt : q < c) :
    ¬ pattern (min a (min (q + b) (3 * q))) (min b (2 * q)) q := by
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  unfold pattern at *
  rcases p with p | p | p | p | p | p <;> omega

private theorem unpaired_two {a b c q : ℕ} (v : Valid a b c) (p : pattern a b c)
    (rq : q % 4 = 2) (lower : 6 ≤ q) (lt : q < b) :
    ¬ pattern (min a (q + c)) q (min c (q + a)) := by
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  unfold pattern at *
  rcases p with p | p | p | p | p | p <;> omega

-- Each ordinary reply lowers just one threshold. In the exceptional column 11,
-- playing 5 can lower the even threshold from 14 to 10 at the same time.
private def reply (a b c : ℕ) : Prop :=
  (∃ u, 5 ≤ u ∧ u % 4 = 1 ∧ u < a ∧ pattern u b c) ∨
  (∃ u, 6 ≤ u ∧ u % 4 = 2 ∧ u < b ∧ pattern a u c) ∨
  (∃ u, 7 ≤ u ∧ u % 4 = 3 ∧ u < c ∧ pattern a b u) ∨
  (5 < a ∧ b = 14 ∧ c = 11)

set_option maxHeartbeats 800000 in
-- The residue split checks both candidate replies for all three even layers.
private theorem has_reply {a b c : ℕ} (v : Valid a b c) (ha : 5 ≤ a) (hb : 6 ≤ b)
    (hc : 7 ≤ c) (small : b ≤ 14) (np : ¬ pattern a b c) : reply a b c := by
  rcases v with ⟨ra, rb, rc, aa, ab, bc, cc⟩
  -- Look up the partner in each direction. If neither odd threshold can be
  -- shortened to its partner, an earlier even layer supplies the reply.
  have finish (A C : ℕ) (hA : 5 ≤ A ∧ A % 4 = 1 ∧ pattern A b c)
      (hC : 7 ≤ C ∧ C % 4 = 3 ∧ pattern a b C)
      (covered : a ≤ A → c ≤ C → (6 < b ∧ pattern a 6 c) ∨ (10 < b ∧ pattern a 10 c)) :
      reply a b c := by
    by_cases lt : A < a
    · exact .inl ⟨A, hA.1, hA.2.1, lt, hA.2.2⟩
    by_cases lt' : C < c
    · exact .inr (.inr (.inl ⟨C, hC.1, hC.2.1, lt', hC.2.2⟩))
    rcases covered (by omega) (by omega) with k | k
    · exact .inr (.inl ⟨6, by decide, by decide, k.1, k.2⟩)
    · exact .inr (.inl ⟨10, by decide, by decide, k.1, k.2⟩)
  have bs : b = 6 ∨ b = 10 ∨ b = 14 := by omega
  have ar : a % 8 = 1 ∨ a % 8 = 5 := by omega
  have cr : c % 8 = 3 ∨ c % 8 = 7 := by omega
  rcases bs with rfl | rfl | rfl
  · apply finish (c - 2) (a + 2)
    · exact ⟨by omega, by omega, .inl ⟨rfl, by omega⟩⟩
    · exact ⟨by omega, by omega, .inl ⟨rfl, rfl⟩⟩
    · intro le1 le2
      exact (np (.inl ⟨rfl, by omega⟩)).elim
  · rcases ar with ar | ar <;> rcases cr with cr | cr
    · apply finish (c - 6) (a - 2) <;> clear finish
      all_goals simp +decide [pattern] at np ⊢; omega
    · apply finish (c + 2) (a - 2) <;> clear finish
      all_goals simp +decide [pattern] at np ⊢; omega
    · apply finish (c - 6) (a + 6) <;> clear finish
      all_goals simp +decide [pattern] at np ⊢; omega
    · apply finish (c + 2) (a + 6) <;> clear finish
      all_goals simp +decide [pattern] at np ⊢; omega
  · by_cases exc : c = 11
    · exact .inr (.inr (.inr ⟨by omega, rfl, exc⟩))
    rcases ar with ar | ar <;> rcases cr with cr | cr
    · apply finish (c + 2) (a + 6) <;> clear finish
      all_goals simp +decide [pattern] at np ⊢; omega
    · by_cases ce : c = 7
      · apply finish (13) (a + 6) <;> clear finish
        all_goals simp +decide [pattern] at np ⊢; omega
      · apply finish (c - 6) (a + 6) <;> clear finish
        all_goals simp +decide [pattern] at np ⊢; omega
    · by_cases ae : a = 13
      · apply finish (c + 2) (7) <;> clear finish
        all_goals simp +decide [pattern] at np ⊢; omega
      · apply finish (c + 2) (a - 2) <;> clear finish
        all_goals simp +decide [pattern] at np ⊢; omega
    · by_cases ce : c = 7
      · by_cases ae : a = 13
        · apply finish (13) (7) <;> clear finish
          all_goals simp +decide [pattern] at np ⊢; omega
        · apply finish (13) (a - 2) <;> clear finish
          all_goals simp +decide [pattern] at np ⊢; omega
      · by_cases ae : a = 13
        · apply finish (c - 6) (7) <;> clear finish
          all_goals simp +decide [pattern] at np ⊢; omega
        · apply finish (c - 6) (a - 2) <;> clear finish
          all_goals simp +decide [pattern] at np ⊢; omega

private theorem two_three {M : Set ℕ} (h1 : 1 ∉ M) (h2 : 2 ∈ M) (h3 : 3 ∈ M) :
    IsSylverPPosition M := by
  refine .intro h1 fun q hq => ?_
  have gen (n : ℕ) (hn : 2 ≤ n) : n ∈ AddSubmonoid.closure M := by
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases e : n = 2
      · exact e ▸ AddSubmonoid.subset_closure h2
      by_cases e' : n = 3
      · exact e' ▸ AddSubmonoid.subset_closure h3
      have k := add_mem (ih (n - 2) (by omega) (by omega)) (AddSubmonoid.subset_closure h2)
      rwa [show n - 2 + 2 = n by omega] at k
  have q1 : q = 1 := by
    by_contra ne
    by_cases z : q = 0
    · exact hq (z ▸ zero_mem _)
    exact hq (gen q (by omega))
  exact .one_mem (by simp [q1])

private theorem board_response {M : Set ℕ} {a b c : ℕ} (v : Valid a b c) (h : Board M a b c)
    (ha : 5 ≤ a) (hb : 6 ≤ b) (hc : 7 ≤ c) (small : b ≤ 14) (np : ¬ pattern a b c) :
    ∃ u ∈ sylverLegalMoves M, ∃ A B C : ℕ, Board (insert u M) A B C ∧
      Valid A B C ∧ 5 ≤ A ∧ 6 ≤ B ∧ 7 ≤ C ∧ pattern A B C ∧ A + B + C < a + b + c := by
  rcases has_reply v ha hb hc small np with ⟨u, hu, ru, lt, hp⟩ | ⟨u, hu, ru, lt, hp⟩ |
    ⟨u, hu, ru, lt, hp⟩ | ⟨gt, rfl, rfl⟩
  · have vv := valid_pattern ru v.rc hu hc hp
    have hh := (play_one v h ru lt).2
    have e1 : min b (2 * u) = b := by have := vv.aa; omega
    have e2 : min c (min (u + b) (3 * u)) = c := by have := vv.ab; have := vv.aa; omega
    rw [e1, e2] at hh
    exact ⟨u, fun hm => (Nat.not_le_of_gt lt) (((h u).mp hm).1 ru), u, b, c, hh, vv, hu, hb, hc, hp,
      by omega⟩
  · have vv := valid_pattern v.ra v.rc ha hc hp
    have hh := (play_two v h ru lt).2
    have e1 : min a (u + c) = a := min_eq_left vv.bc
    have e2 : min c (u + a) = c := by have := vv.ab; omega
    rw [e1, e2] at hh
    exact ⟨u, fun hm => (Nat.not_le_of_gt lt) (((h u).mp hm).2.1 ru),
      a, u, c, hh, vv, ha, hu, hc, hp, by omega⟩
  · have vv := valid_pattern v.ra ru ha hu hp
    have hh := (play_three v h ru lt).2
    have e1 : min b (2 * u) = b := by have := vv.cc; omega
    have e2 : min a (min (u + b) (3 * u)) = a := by have := vv.bc; have := vv.cc; omega
    rw [e1, e2] at hh
    exact ⟨u, fun hm => (Nat.not_le_of_gt lt) (((h u).mp hm).2.2 ru),
      a, b, u, hh, vv, ha, hb, hu, hp, by omega⟩
  · have hh := play_one v h (q := 5) (by decide) gt
    exact ⟨5, fun hm => (Nat.not_le_of_gt gt) (((h 5).mp hm).1 (by decide)), 5, 10, 11, hh.2,
      hh.1, by decide, by decide, by decide, Or.inr (.inl ⟨rfl, rfl, rfl⟩), by omega⟩

private theorem winning_board {M : Set ℕ} {a b c : ℕ} (h : Board M a b c) (v : Valid a b c)
    (ha : 5 ≤ a) (hb : 6 ≤ b) (hc : 7 ≤ c) (p : pattern a b c) : IsSylverPPosition M := by
  induction e : a + b + c using Nat.strong_induction_on generalizing M a b c with
  | ind total ih =>
    have safe (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 3) : j ∉ M := by
      intro hj
      obtain ⟨ja, jb, jc⟩ := (h j).mp (AddSubmonoid.subset_closure hj)
      omega
    refine .intro (safe 1 (by decide) (by decide)) fun q hq => ?_
    by_cases q1 : q = 1
    · subst q
      exact .one_mem (Set.mem_insert ..)
    have hpos : q ≠ 0 := fun z => hq (z ▸ zero_mem _)
    have one := safe 1 (by decide) (by decide)
    by_cases tiny : q ≤ 3
    · have q23 : q = 2 ∨ q = 3 := by omega
      rcases q23 with rfl | rfl
      · have hh := (play_two (q := 2) v h (by decide) (by omega)).2
        have legal : 3 ∈ sylverLegalMoves (insert 2 M) := by
          intro hm
          have k := ((hh 3).mp hm).2.2 (by decide)
          omega
        exact .move legal (two_three (by simp [one]) (by simp) (by simp))
      · have hh := (play_three (q := 3) v h (by decide) (by omega)).2
        have legal : 2 ∈ sylverLegalMoves (insert 3 M) := by
          intro hm
          have k := ((hh 2).mp hm).2.1 (by decide)
          omega
        exact .move legal (two_three (by simp [one]) (by simp) (by simp))
    have next {A B C : ℕ} (vv : Valid A B C) (hh : Board (insert q M) A B C)
        (la : 5 ≤ A) (lb : 6 ≤ B) (lc : 7 ≤ C) (sm : B ≤ 14)
        (np : ¬ pattern A B C) (le : A + B + C ≤ a + b + c) : IsSylverNPosition (insert q M) := by
      obtain ⟨u, hu, U, V, W, hh', vv', lu, lv, lw, p', dec⟩ := board_response vv hh la lb lc sm np
      exact .move hu (ih (U + V + W) (by omega) hh' vv' lu lv lw p' rfl)
    have lim : b ≤ 14 := by unfold pattern at p; omega
    have gap : ¬ above a b c q := fun H => hq ((h q).mpr H)
    by_cases r1 : q % 4 = 1
    · have lt : q < a := by unfold above at gap; omega
      obtain ⟨vv, hh⟩ := play_one v h r1 lt
      exact next vv hh (by omega) (by omega) (by omega) (by omega)
        (unpaired_one v p r1 (by omega) lt) (by omega)
    by_cases r3 : q % 4 = 3
    · have lt : q < c := by unfold above at gap; omega
      obtain ⟨vv, hh⟩ := play_three v h r3 lt
      exact next vv hh (by omega) (by omega) (by omega) (by omega)
        (unpaired_three v p r3 (by omega) lt) (by omega)
    have r2 : q % 4 = 2 := by unfold above at gap; omega
    have lt : q < b := by unfold above at gap; omega
    obtain ⟨vv, hh⟩ := play_two v h r2 lt
    exact next vv hh (by omega) (by omega) (by omega) (by omega)
      (unpaired_two v p r2 (by omega) lt) (by omega)

private theorem winning_generators {x y b a c : ℕ} (ra : a % 4 = 1) (rc : c % 4 = 3)
    (ha : 5 ≤ a) (hc : 7 ≤ c) (hb : 6 ≤ b) (p : pattern a b c)
    (order : (x = a ∧ y = c) ∨ (x = c ∧ y = a)) : IsSylverPPosition {4, x, y, b} := by
  have v := valid_pattern ra rc ha hc p
  apply winning_board (a := a) (b := b) (c := c) _ v ha hb hc p
  apply board_of v
  · intro n hn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hn
    have rb := v.rb
    unfold above
    omega
  · exact AddSubmonoid.subset_closure (by simp)
  · apply AddSubmonoid.subset_closure
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega
  · exact AddSubmonoid.subset_closure (by simp)
  · apply AddSubmonoid.subset_closure
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    omega

end SylverCoinage
@[expose] public section

/-- **Four-element P-positions containing 4.** Let $x > 1$ be a natural number. If
$x \equiv 1 \pmod 4$, then $\{4, x, x + 2, 6\}$ is a P-position; if $x \equiv 7 \pmod 8$, then
$\{4, x, x + 2, 10\}$ is a P-position; if $x \equiv 5 \pmod 8$, then $\{4, x, x + 6, 10\}$ is
a P-position; and if $x \equiv 1 \pmod 8$, then $\{4, x, x + 6, 14\}$ is a P-position.

In each case $x$ is odd. The analogous claim that $\{4, x, x - 2, 14\}$ is a P-position for
$x \equiv 5 \pmod 8$ is false: for $x = 13$, $\{4, 11, 13, 14\}$ is an N-position, since naming
$5$ wins.

Source: Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
Proposition 8 (`integers-2024-G2-prop-8`). -/
public theorem isSylverPPosition_four_odd_pair_even {x : ℕ} (hx : 1 < x) :
    (x % 4 = 1 → IsSylverPPosition {4, x, x + 2, 6}) ∧
      (x % 8 = 7 → IsSylverPPosition {4, x, x + 2, 10}) ∧
      (x % 8 = 5 → IsSylverPPosition {4, x, x + 6, 10}) ∧
      (x % 8 = 1 → IsSylverPPosition {4, x, x + 6, 14}) := by
  refine ⟨fun r => ?_, fun r => ?_, fun r => ?_, fun r => ?_⟩
  · apply SylverCoinage.winning_generators (a := x) (c := x+2) <;>
      first | exact r | (unfold SylverCoinage.pattern; omega) | omega
  · apply SylverCoinage.winning_generators (a := x+2) (c := x) <;>
      first | (unfold SylverCoinage.pattern; omega) | omega
  · apply SylverCoinage.winning_generators (a := x) (c := x+6) <;>
      first | (unfold SylverCoinage.pattern; omega) | omega
  · apply SylverCoinage.winning_generators (a := x) (c := x+6) <;>
      first | (unfold SylverCoinage.pattern; omega) | omega

end

end MetaMathlibExt
