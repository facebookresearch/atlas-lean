/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Ring

/-!
# Wilf-equivalence and count for signed inversion sequences avoiding three patterns

We prove the Wilf-equivalence and common counting formula of Mansour and Safadi's
Lemma 2: the sets `B = {0̄0̄, 0̄0, 01̄}` and `C = {0̄0, 0̄1, 01̄}` of length-2 signed
patterns have the same avoidance counts, and that count is
`1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j !`.

Splitting avoiders by the bar on the first entry gives the recurrence for `B`:
after a barred zero the tail shifts down by one, while after an unbarred zero the
tail has at most one bar, of magnitude zero. For `C`, after a barred zero every
entry is barred, while after an unbarred zero the bars form a suffix of zeros,
counted by the position of the first bar.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 2.
-/

namespace MetaMathlibExt

open Nat

namespace signedInvSeq_wilf_and_count_b0b0_b00_0b1

private abbrev Entry := ℕ × Bool

private abbrev patternsB : Finset SignedPattern2 :=
  {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩}

private abbrev patternsC : Finset SignedPattern2 :=
  {⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩}

-- A barred entry has no later entry of equal magnitude; an unbarred entry has
-- no later barred entry of strictly greater magnitude.
private def BAllowed (x y : Entry) : Prop :=
  (x.2 = true → x.1 ≠ y.1) ∧ (x.2 = false → y.2 = true → y.1 ≤ x.1)

-- Between entries of different bars, magnitudes strictly decrease after a bar
-- and weakly decrease after an unbarred entry.
private def CAllowed (x y : Entry) : Prop :=
  (x.2 = true → y.2 = false → y.1 < x.1) ∧ (x.2 = false → y.2 = true → y.1 ≤ x.1)

private def Pairwise (R : Entry → Entry → Prop) {n : ℕ} (e : Fin n → Entry) : Prop :=
  ∀ i j, i < j → R (e i) (e j)

private theorem b_pair (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ patternsB ↔ BAllowed x y := by
  cases hx : x.2 <;> cases hy : y.2 <;>
    simp [patternsB, BAllowed, hx, hy, SignedPattern2.mk.injEq, compare_lt_iff_lt, not_lt]

private theorem c_pair (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ patternsC ↔ CAllowed x y := by
  cases hx : x.2 <;> cases hy : y.2 <;>
    simp [patternsC, CAllowed, hx, hy, SignedPattern2.mk.injEq, compare_lt_iff_lt, not_lt]
  omega

private theorem avoids_iff (B : Finset SignedPattern2) (R : Entry → Entry → Prop)
    (pair : ∀ x y : Entry, ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B ↔ R x y)
    {n : ℕ} (e : Fin n → Entry) :
    (∀ p ∈ B, ¬ SignedInvSeqContains e p) ↔ Pairwise R e := by
  constructor
  · intro h i j hij
    exact (pair _ _).mp fun hm =>
      h _ hm ((signedInvSeqContains_iff e _).mpr ⟨i, j, hij, rfl, rfl, rfl⟩)
  · rintro h p hm hc
    obtain ⟨i, j, hij, ho, hs, ht⟩ := (signedInvSeqContains_iff e p).mp hc
    apply (pair _ _).mpr (h i j hij)
    simpa only [ho, hs, ht] using hm

private theorem count_eq_card (B : Finset SignedPattern2) (R : Entry → Entry → Prop)
    (pair : ∀ x y : Entry, ⟨compare x.1 y.1, x.2, y.2⟩ ∉ B ↔ R x y) (n : ℕ) :
    signedInvAvoidCount B n =
      Nat.card {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val) ∧ Pairwise R e} :=
  (signedInvAvoidCount_eq_card B n).trans
    (Nat.card_congr (Equiv.subtypeEquivRight fun e => and_congr_right' (avoids_iff B R pair e)))

private theorem pairwise_cons (R : Entry → Entry → Prop) {n : ℕ} (x : Entry)
    (e : Fin n → Entry) :
    Pairwise R (Fin.cons x e) ↔ Pairwise R e ∧ ∀ i, R x (e i) := by
  constructor
  · intro h
    exact ⟨fun i j hij => by simpa using h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij),
      fun i => by simpa using h 0 i.succ (Fin.succ_pos i)⟩
  · rintro ⟨h, hx⟩ i j hij
    revert hij
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (by simp) (fun j => ?_) j
      simpa using hx j
    · refine Fin.cases (by simp) (fun j => ?_) j
      simpa using h i j

private theorem b_allowed_zero_false (y : Entry) :
    BAllowed (0, false) y ↔ (y.2 = true → y.1 = 0) := by
  simp [BAllowed]

private theorem b_allowed_zero_true (y : Entry) : BAllowed (0, true) y ↔ 0 < y.1 := by
  simp [BAllowed]

private theorem c_allowed_zero_false (y : Entry) :
    CAllowed (0, false) y ↔ (y.2 = true → y.1 = 0) := by
  simp [CAllowed]

private theorem c_allowed_zero_true (y : Entry) : CAllowed (0, true) y ↔ y.2 = true := by
  cases hy : y.2 <;> simp [CAllowed, hy]

private theorem head_val_zero {n : ℕ} {e : Fin (n + 1) → Entry}
    (hb : ∀ i, (e i).1 ≤ i.val) : (e 0).1 = 0 :=
  Nat.eq_zero_of_le_zero (by simpa using hb 0)

private theorem head_eq {n : ℕ} (s : Bool) {e : Fin (n + 1) → Entry}
    (hb : ∀ i, (e i).1 ≤ i.val) (hs : (e 0).2 = s) : e 0 = (0, s) :=
  Prod.ext (head_val_zero hb) hs

private theorem cons_pairwise {n : ℕ} (R : Entry → Entry → Prop) {e : Fin (n + 1) → Entry}
    (h : Pairwise R e) : Pairwise R (Fin.cons (e 0) (Fin.tail e)) := by
  simpa [Fin.cons_self_tail] using h

-- Splitting off the head entry with a prescribed bar.
private noncomputable def consTailEquiv {n : ℕ} (R : Entry → Entry → Prop) (s : Bool)
    (S : Entry → Prop) (hS : ∀ y, R (0, s) y ↔ S y) :
    {e : {e : Fin (n + 1) → Entry // (∀ i, (e i).1 ≤ i.val) ∧ Pairwise R e} //
      (e.val 0).2 = s} ≃
    {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise R e ∧ ∀ i, S (e i)} where
  toFun e :=
    ⟨Fin.tail e.val.val, fun i => e.val.property.1 i.succ,
      ((pairwise_cons R _ _).mp (cons_pairwise R e.val.property.2)).1,
      fun i =>
        (hS _).mp
          (head_eq s e.val.property.1 e.property ▸
            ((pairwise_cons R _ _).mp (cons_pairwise R e.val.property.2)).2 i)⟩
  invFun t :=
    ⟨⟨Fin.cons (α := fun _ => Entry) (0, s) t.val, fun i => by
        induction i using Fin.cases with
        | zero => simp
        | succ i => exact t.property.1 i,
      (pairwise_cons R _ _).mpr
        ⟨t.property.2.1, fun i => (hS _).mpr (t.property.2.2 i)⟩⟩, by simp⟩
  left_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    have hhead : e.val.val 0 = (0, s) := head_eq s e.val.property.1 e.property
    change Fin.cons (α := fun _ => Entry) (0, s) (Fin.tail e.val.val) = e.val.val
    rw [← hhead]
    exact Fin.cons_self_tail _
  right_inv t := by
    apply Subtype.ext
    change Fin.tail (Fin.cons (α := fun _ => Entry) (0, s) t.val) = t.val
    exact Fin.tail_cons _ _

private noncomputable def consSplit {n : ℕ} (R : Entry → Entry → Prop)
    (SF SB : Entry → Prop)
    (hF : ∀ y, R (0, false) y ↔ SF y) (hB : ∀ y, R (0, true) y ↔ SB y) :
    {e : Fin (n + 1) → Entry // (∀ i, (e i).1 ≤ i.val) ∧ Pairwise R e} ≃
      {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise R e ∧ ∀ i, SF (e i)} ⊕
      {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise R e ∧ ∀ i, SB (e i)} := by
  classical
  refine (Equiv.sumCompl (fun e : {e : Fin (n + 1) → Entry //
    (∀ i, (e i).1 ≤ i.val) ∧ Pairwise R e} => (e.val 0).2 = false)).symm.trans ?_
  refine Equiv.sumCongr (consTailEquiv R false SF hF) ?_
  refine (Equiv.subtypeEquivRight (fun e => ?_)).trans (consTailEquiv R true SB hB)
  cases _ : (e.val 0).2 <;> simp

private abbrev BAvoiders (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val) ∧ Pairwise BAllowed e}

private abbrev BUnbarTail (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise BAllowed e ∧
    ∀ i, (e i).2 = true → (e i).1 = 0}

private abbrev BBarTail (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise BAllowed e ∧ ∀ i, 0 < (e i).1}

private abbrev CAvoiders (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val) ∧ Pairwise CAllowed e}

private abbrev CUnbarTail (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise CAllowed e ∧
    ∀ i, (e i).2 = true → (e i).1 = 0}

private abbrev CBarTail (n : ℕ) :=
  {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise CAllowed e ∧
    ∀ i, (e i).2 = true}

private instance bUnbarTailFinite (n : ℕ) : Finite (BUnbarTail n) :=
  Finite.of_injective
    (fun (e : BUnbarTail n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1 + 1)),
        (e.val i).2))
    (by
      intro e f hef
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun a => (a i).1.val) hef) (congrArg (fun a => (a i).2) hef))

private instance bBarTailFinite (n : ℕ) : Finite (BBarTail n) :=
  Finite.of_injective
    (fun (e : BBarTail n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1 + 1)),
        (e.val i).2))
    (by
      intro e f hef
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun a => (a i).1.val) hef) (congrArg (fun a => (a i).2) hef))

private instance cUnbarTailFinite (n : ℕ) : Finite (CUnbarTail n) :=
  Finite.of_injective
    (fun (e : CUnbarTail n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1 + 1)),
        (e.val i).2))
    (by
      intro e f hef
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun a => (a i).1.val) hef) (congrArg (fun a => (a i).2) hef))

private instance cBarTailFinite (n : ℕ) : Finite (CBarTail n) :=
  Finite.of_injective
    (fun (e : CBarTail n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1 + 1)),
        (e.val i).2))
    (by
      intro e f hef
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun a => (a i).1.val) hef) (congrArg (fun a => (a i).2) hef))

private abbrev Unbarred {n : ℕ} (e : Fin n → Entry) : Prop := ∀ i, (e i).2 = false

private theorem prod_range_add_two (k : ℕ) :
    (∏ i ∈ Finset.range k, (i + 2)) = (k + 1)! := by
  have h : (∏ i ∈ Finset.range (k + 1), (i + 1)) = ∏ i ∈ Finset.range k, (i + 2) := by
    rw [Finset.prod_range_succ', Nat.zero_add, mul_one]
  rw [← h, Finset.prod_range_add_one_eq_factorial]

-- Words with bounds shifted by one are counted by the next factorial.
private theorem card_shifted_digits (n : ℕ) :
    Nat.card ((i : Fin n) → Fin (i.val + 2)) = (n + 1)! := by
  rw [Nat.card_pi]
  simp only [Nat.card_fin]
  rw [Fin.prod_univ_eq_prod_range (fun i => i + 2), prod_range_add_two]

-- Tails with a constant bar tag are unsigned words with shifted bounds.
private noncomputable def constTagTailEquiv {n : ℕ} (R : Entry → Entry → Prop)
    (S : Entry → Prop) (s : Bool) (plain : ∀ a b, R (a, s) (b, s)) (hS : ∀ a, S (a, s)) :
    {t : {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise R e ∧ ∀ i, S (e i)} //
      ∀ i, (t.val i).2 = s} ≃ ((i : Fin n) → Fin (i.val + 2)) where
  toFun t i := ⟨(t.val.val i).1, by have h := t.val.property.1 i; omega⟩
  invFun a :=
    ⟨⟨fun i => ((a i).val, s), fun i => Nat.le_of_lt_succ (a i).isLt,
      fun i j _ => plain (a i).val (a j).val, fun i => hS _⟩, fun _ => rfl⟩
  left_inv t := Subtype.ext (Subtype.ext (funext fun i => Prod.ext rfl (t.property i).symm))
  right_inv a := by rfl

private theorem b_allowed_shift (x y : Entry) :
    BAllowed (x.1 + 1, x.2) (y.1 + 1, y.2) ↔ BAllowed x y := by
  simp [BAllowed]

private theorem b_allowed_sub_one {a b : ℕ} {s₁ s₂ : Bool} (ha : 0 < a) (hb : 0 < b) :
    BAllowed (a - 1, s₁) (b - 1, s₂) ↔ BAllowed (a, s₁) (b, s₂) := by
  cases s₁ <;> cases s₂ <;>
    simp [BAllowed]
  all_goals constructor
  all_goals omega

-- After a barred zero, shifting magnitudes down by one gives an avoider.
private noncomputable def bBarTailEquiv (n : ℕ) : BBarTail n ≃ BAvoiders n where
  toFun t :=
    ⟨fun i => ((t.val i).1 - 1, (t.val i).2), fun i => by
      have h := t.property.1 i
      change (t.val i).1 - 1 ≤ i.val
      omega,
      fun i j hij =>
        (b_allowed_sub_one (t.property.2.2 i) (t.property.2.2 j)).mpr
          (t.property.2.1 i j hij)⟩
  invFun s :=
    ⟨fun i => ((s.val i).1 + 1, (s.val i).2), fun i => by
      have h := s.property.1 i
      change (s.val i).1 + 1 ≤ i.val + 1
      omega, fun i j hij => (b_allowed_shift _ _).mpr (s.property.2 i j hij),
      fun i => Nat.succ_pos _⟩
  left_inv t := by
    apply Subtype.ext
    funext i
    exact Prod.ext (Nat.sub_add_cancel (t.property.2.2 i)) rfl
  right_inv s := by
    apply Subtype.ext
    funext i
    exact Prod.ext (Nat.add_sub_cancel _ _) rfl

private abbrev ShiftDigits (n : ℕ) := (i : Fin n) → Fin (i.val + 2)

-- A one-bar magnitude word: the bar has magnitude zero, later magnitudes are nonzero.
private def OneBarPred {n : ℕ} (k : Fin n) (i : Fin n) (m : Fin (i.val + 2)) : Prop :=
  (i = k → m.val = 0) ∧ (k < i → m.val ≠ 0)

private abbrev PointedB (n : ℕ) :=
  {q : Fin n × ShiftDigits n // ∀ i, OneBarPred q.1 i (q.2 i)}

private def mark {n : ℕ} (a : ShiftDigits n) (k : Fin n) (i : Fin n) : Entry :=
  ((a i).val, decide (i = k))

private theorem mark_pairwise {n : ℕ} {a : ShiftDigits n} {k : Fin n}
    (h : ∀ i, OneBarPred k i (a i)) : Pairwise BAllowed (mark a k) := by
  intro i j hij
  by_cases hi : i = k
  · subst hi
    have hk : (a i).val = 0 := (h i).1 rfl
    have hj : (a j).val ≠ 0 := (h j).2 hij
    have e1 : mark a i i = (0, true) := Prod.ext hk (decide_eq_true rfl)
    have e2 : mark a i j = ((a j).val, false) := Prod.ext rfl (decide_eq_false hij.ne')
    rw [e1, e2]
    exact ⟨fun _ he => hj he.symm, fun hf => (Bool.false_ne_true hf.symm).elim⟩
  · by_cases hj : j = k
    · subst hj
      have hk : (a j).val = 0 := (h j).1 rfl
      have e1 : mark a j i = ((a i).val, false) := Prod.ext rfl (decide_eq_false hi)
      have e2 : mark a j j = (0, true) := Prod.ext hk (decide_eq_true rfl)
      rw [e1, e2]
      exact ⟨fun hf => (Bool.false_ne_true hf).elim, fun _ _ => Nat.zero_le _⟩
    · have e1 : mark a k i = ((a i).val, false) := Prod.ext rfl (decide_eq_false hi)
      have e2 : mark a k j = ((a j).val, false) := Prod.ext rfl (decide_eq_false hj)
      rw [e1, e2]
      exact ⟨fun hf => (Bool.false_ne_true hf).elim,
        fun _ hf => (Bool.false_ne_true hf).elim⟩

private noncomputable def bPointedEquiv (n : ℕ) :
    PointedB n ≃ {t : BUnbarTail n // ¬ Unbarred t.val} := by
  classical
  refine Equiv.ofBijective (fun q : PointedB n =>
    (⟨⟨mark q.val.2 q.val.1, fun i => Nat.le_of_lt_succ (q.val.2 i).isLt,
      mark_pairwise q.property, fun i hi =>
        (q.property i).1 (of_decide_eq_true hi)⟩, fun hu => by simpa [mark] using hu q.val.1⟩ :
      {t : BUnbarTail n // ¬ Unbarred t.val})) ⟨?_, ?_⟩
  · rintro ⟨⟨k, a⟩, ha⟩ ⟨⟨k', a'⟩, ha'⟩ heq
    have he : mark a k = mark a' k' :=
      congrArg (fun t : {t : BUnbarTail n // ¬ Unbarred t.val} => t.val.val) heq
    have hkk : (mark a k k).2 = true := by simp [mark]
    have h2 := congrArg (fun e : Fin n → Entry => (e k).2) he
    rw [hkk] at h2
    have hk : k = k' := of_decide_eq_true h2.symm
    subst hk
    apply Subtype.ext
    refine Prod.ext rfl (funext fun i => Fin.ext ?_)
    exact congrArg (fun e : Fin n → Entry => (e i).1) he
  · intro t
    have hex : ∃ k, (t.val.val k).2 = true := by
      simpa [Unbarred, Bool.not_eq_false] using t.property
    obtain ⟨k, hk⟩ := hex
    let a : ShiftDigits n :=
      fun i => ⟨(t.val.val i).1, Nat.lt_succ_of_le (t.val.property.1 i)⟩
    have hbar0 : ∀ i, (t.val.val i).2 = true → (t.val.val i).1 = 0 := t.val.property.2.2
    have hpair := t.val.property.2.1
    refine ⟨⟨⟨k, a⟩, fun i => ⟨?_, ?_⟩⟩, ?_⟩
    · intro hik
      subst hik
      exact hbar0 i hk
    · intro hki
      have hne := (hpair k i hki).1 hk
      have hk0 := hbar0 k hk
      rw [hk0] at hne
      exact Ne.symm hne
    · apply Subtype.ext
      apply Subtype.ext
      funext i
      change mark a k i = t.val.val i
      by_cases hi : i = k
      · subst hi
        exact Prod.ext rfl (by rw [hk]; exact decide_eq_true rfl)
      · have hfalse : (t.val.val i).2 = false := by
          by_contra hcon
          have htrue : (t.val.val i).2 = true := by
            simpa only [Bool.not_eq_false] using hcon
          have hi0 := hbar0 i htrue
          have hk0 := hbar0 k hk
          rcases lt_or_gt_of_ne hi with hlt | hgt
          · exact ((hpair i k hlt).1 htrue) (by rw [hi0, hk0])
          · exact ((hpair k i hgt).1 hk) (by rw [hk0, hi0])
        exact Prod.ext rfl (by rw [hfalse]; exact decide_eq_false hi)

private def subOneEquiv (t : ℕ) : {m : Fin (t + 2) // m.val ≠ 0} ≃ Fin (t + 1) where
  toFun m := ⟨m.val.val - 1, by have h := m.val.isLt; omega⟩
  invFun m := ⟨⟨m.val + 1, by have h := m.isLt; omega⟩, by change m.val + 1 ≠ 0; omega⟩
  left_inv m := Subtype.ext (Fin.ext (Nat.sub_add_cancel (Nat.pos_of_ne_zero m.property)))
  right_inv m := Fin.ext (Nat.add_sub_cancel _ _)

private theorem fiber_card {n : ℕ} (k i : Fin n) :
    Nat.card {m : Fin (i.val + 2) // OneBarPred k i m} =
      (if i.val < k.val then i.val + 2 else if i.val = k.val then 1 else i.val + 1) := by
  rcases lt_trichotomy i.val k.val with hlt | heq | hgt
  · rw [ite_eq_left hlt]
    have hik : i ≠ k := fun hcon => hlt.ne (congrArg Fin.val hcon)
    have hki : ¬ k < i := fun hcon => (not_lt.mpr hlt.le) (Fin.lt_def.mp hcon)
    rw [Nat.card_congr
      (Equiv.subtypeUnivEquiv (fun m => ⟨fun hcon => (hik hcon).elim,
        fun hcon => (hki hcon).elim⟩)), Nat.card_fin]
  · have hik : i = k := Fin.ext heq
    rw [ite_eq_right (not_lt.mpr heq.ge), ite_eq_left heq, Nat.card_eq_one_iff_unique]
    constructor
    · apply Subsingleton.intro
      intro x y
      apply Subtype.ext
      apply Fin.ext
      have hx := x.property.1 hik
      have hy := y.property.1 hik
      omega
    · exact ⟨⟨⟨0, by omega⟩, fun _ => rfl,
        fun hcon => ((not_lt.mpr heq.le) (Fin.lt_def.mp hcon)).elim⟩⟩
  · have hik : i ≠ k := fun hcon => hgt.ne' (congrArg Fin.val hcon)
    have hki : k < i := Fin.lt_def.mpr hgt
    have hiff : ∀ m : Fin (i.val + 2), OneBarPred k i m ↔ m.val ≠ 0 :=
      fun m => ⟨fun h => h.2 hki, fun h => ⟨fun hcon => (hik hcon).elim, fun _ => h⟩⟩
    rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right (ne_of_gt hgt),
      Nat.card_congr (Equiv.subtypeEquivRight hiff),
      Nat.card_congr (subOneEquiv i.val), Nat.card_fin]

private theorem prod_oneBar_fiber (k n : ℕ) (hk : k + 1 ≤ n) :
    (∏ i ∈ Finset.range n,
      (if i < k then i + 2 else if i = k then 1 else i + 1)) = n ! := by
  induction n, hk using Nat.le_induction with
  | base =>
    have hcongr : ∀ i ∈ Finset.range k,
        (if i < k then i + 2 else if i = k then 1 else i + 1) = i + 2 :=
      fun i hi => ite_eq_left (Finset.mem_range.mp hi)
    have hgk : (if k < k then k + 2 else if k = k then 1 else k + 1) = 1 := by
      rw [ite_eq_right (lt_irrefl k), ite_eq_left rfl]
    rw [Finset.prod_range_succ, Finset.prod_congr rfl hcongr, hgk, prod_range_add_two,
      mul_one]
  | succ n hkn ih =>
    have hnk : k < n := Nat.lt_of_succ_le hkn
    have hgn : (if n < k then n + 2 else if n = k then 1 else n + 1) = n + 1 := by
      rw [ite_eq_right (not_lt.mpr hnk.le), ite_eq_right (ne_of_gt hnk)]
    rw [Finset.prod_range_succ, ih, hgn, Nat.factorial_succ]
    ring

private theorem card_pointed_fiber {n : ℕ} (k : Fin n) :
    Nat.card {a : ShiftDigits n // ∀ i, OneBarPred k i (a i)} = n ! := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (β := fun i : Fin n => Fin (i.val + 2))
      (p := fun (i : Fin n) (m : Fin (i.val + 2)) => OneBarPred k i m)), Nat.card_pi]
  trans ∏ i ∈ Finset.range n,
    (if i < k.val then i + 2 else if i = k.val then 1 else i + 1)
  · rw [← Fin.prod_univ_eq_prod_range
      (fun i => if i < k.val then i + 2 else if i = k.val then 1 else i + 1)]
    refine Finset.prod_congr rfl fun i _ => fiber_card k i
  · exact prod_oneBar_fiber k.val n k.isLt

private theorem card_b_unbarred_with_bar (n : ℕ) :
    Nat.card {t : BUnbarTail n // ¬ Unbarred t.val} = n * n ! := by
  rw [← Nat.card_congr (bPointedEquiv n),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (k : Fin n) (a : ShiftDigits n) => ∀ i, OneBarPred k i (a i))), Nat.card_sigma]
  simp only [card_pointed_fiber, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_id]

private theorem card_b_unbar_tail (n : ℕ) : Nat.card (BUnbarTail n) = (n + 1)! + n * n ! := by
  classical
  rw [← Nat.card_congr (Equiv.sumCompl (fun t : BUnbarTail n => Unbarred t.val)),
    Nat.card_sum,
    Nat.card_congr (constTagTailEquiv BAllowed (fun y => y.2 = true → y.1 = 0) false
      (fun a b => by simp [BAllowed]) (fun a => by simp)), card_shifted_digits,
    card_b_unbarred_with_bar]

private theorem b_count_succ (n : ℕ) :
    signedInvAvoidCount patternsB (n + 1) =
      signedInvAvoidCount patternsB n + (2 * n + 1) * n ! := by
  rw [count_eq_card patternsB BAllowed b_pair (n + 1),
    Nat.card_congr
      (consSplit BAllowed _ _ b_allowed_zero_false b_allowed_zero_true), Nat.card_sum,
    card_b_unbar_tail, Nat.card_congr (bBarTailEquiv n),
    ← count_eq_card patternsB BAllowed b_pair n, Nat.factorial_succ]
  ring

private theorem b_count (n : ℕ) :
    signedInvAvoidCount patternsB n = 1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j ! := by
  induction n with
  | zero => simp [signedInvAvoidCount_zero]
  | succ n ih =>
    rw [b_count_succ, ih, Finset.sum_range_succ]
    ring

-- After a bar, no unbarred entry can follow: bars form a suffix.
private theorem c_bars_suffix {n : ℕ} (e : CUnbarTail n) {i j : Fin n} (hij : i < j)
    (hi : (e.val i).2 = true) : (e.val j).2 = true := by
  cases hj : (e.val j).2
  · exfalso
    have h := (e.property.2.1 i j hij).1 hi hj
    have h0 := e.property.2.2 i hi
    omega
  · rfl

private noncomputable def cFirstBar {n : ℕ} (e : CUnbarTail n) : Fin (n + 1) := by
  classical
  exact if h : (Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).Nonempty
    then ((Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min' h).castSucc
    else Fin.last n

private theorem cFirstBar_spec {n : ℕ} (e : CUnbarTail n) :
    (∀ i, i.val < (cFirstBar e).val → (e.val i).2 = false) ∧
    (∀ i, (cFirstBar e).val ≤ i.val → e.val i = (0, true)) := by
  classical
  by_cases h : (Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).Nonempty
  · have hk : cFirstBar e =
        ((Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min' h).castSucc := by
      simp only [cFirstBar, dite_eq_left h]
    have hkv : (cFirstBar e).val =
        ((Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min' h).val := by
      rw [hk]
      exact Fin.val_castSucc _
    have hb0 : (e.val ((Finset.univ.filter
        (fun i : Fin n => (e.val i).2 = true)).min' h)).2 = true :=
      (Finset.mem_filter.mp
        ((Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min'_mem h)).2
    constructor
    · intro i hi
      cases hb : (e.val i).2
      · rfl
      · exfalso
        have hmem : i ∈ Finset.univ.filter (fun i : Fin n => (e.val i).2 = true) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩
        have hle := (Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min'_le i hmem
        have hlt : ((Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min' h).val ≤
            i.val := Fin.le_def.mp hle
        omega
    · intro i hi
      have hle : (Finset.univ.filter (fun i : Fin n => (e.val i).2 = true)).min' h ≤ i :=
        Fin.le_def.mpr (hkv ▸ hi)
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hbi : (e.val i).2 = true := heq ▸ hb0
        exact Prod.ext (e.property.2.2 i hbi) hbi
      · have hbi := c_bars_suffix e hlt hb0
        exact Prod.ext (e.property.2.2 i hbi) hbi
  · have hk : cFirstBar e = Fin.last n := by
      simp only [cFirstBar, dite_eq_right h]
    have hkv : (cFirstBar e).val = n := by
      rw [hk]
      exact Fin.val_last n
    constructor
    · intro i _
      cases hb : (e.val i).2
      · rfl
      · exact (h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hb⟩⟩).elim
    · intro i hi
      have hlt := i.isLt
      exfalso
      omega

private abbrev PointedC (n : ℕ) :=
  {q : Fin (n + 1) × ShiftDigits n // ∀ i, q.1.val ≤ i.val → (q.2 i).val = 0}

private def cMark {n : ℕ} (k : Fin (n + 1)) (a : ShiftDigits n) (i : Fin n) : Entry :=
  if _ : i.val < k.val then ((a i).val, false) else (0, true)

private theorem cMark_bounds {n : ℕ} (k : Fin (n + 1)) (a : ShiftDigits n) (i : Fin n) :
    (cMark k a i).1 ≤ i.val + 1 := by
  unfold cMark
  by_cases hi : i.val < k.val
  · rw [dite_eq_left hi]
    exact Nat.le_of_lt_succ (a i).isLt
  · rw [dite_eq_right hi]
    exact Nat.zero_le _

private theorem cMark_pairwise {n : ℕ} (k : Fin (n + 1)) (a : ShiftDigits n) :
    Pairwise CAllowed (cMark k a) := by
  intro i j hij
  unfold cMark
  by_cases hi : i.val < k.val
  · by_cases hj : j.val < k.val
    · rw [dite_eq_left hi, dite_eq_left hj]
      simp [CAllowed]
    · rw [dite_eq_left hi, dite_eq_right hj]
      exact ⟨fun hf => (Bool.false_ne_true hf).elim, fun _ _ => Nat.zero_le _⟩
  · by_cases hj : j.val < k.val
    · have hijv := Fin.lt_def.mp hij
      exact (hi (hijv.trans hj)).elim
    · rw [dite_eq_right hi, dite_eq_right hj]
      simp [CAllowed]

private theorem cMark_bars0 {n : ℕ} (k : Fin (n + 1)) (a : ShiftDigits n) (i : Fin n)
    (hi2 : (cMark k a i).2 = true) : (cMark k a i).1 = 0 := by
  unfold cMark at hi2 ⊢
  by_cases hi : i.val < k.val
  · rw [dite_eq_left hi] at hi2
    exact (Bool.false_ne_true hi2).elim
  · rw [dite_eq_right hi]

private theorem mark_firstBar {n : ℕ} (k : Fin (n + 1)) (a : ShiftDigits n) :
    cFirstBar ⟨cMark k a, cMark_bounds k a, cMark_pairwise k a,
      fun i hi2 => cMark_bars0 k a i hi2⟩ = k := by
  classical
  have hbar : ∀ i : Fin n, (cMark k a i).2 = true ↔ ¬ i.val < k.val := by
    intro i
    unfold cMark
    by_cases hi : i.val < k.val
    · rw [dite_eq_left hi]
      simp [hi]
    · rw [dite_eq_right hi]
      simp [hi]
  by_cases h : (Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true)).Nonempty
  · have hmem : ∀ i : Fin n,
        i ∈ Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true) ↔ k.val ≤ i.val := by
      intro i
      rw [Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      exact ⟨fun hb => not_lt.mp ((hbar i).mp hb), fun hle => (hbar i).mpr (not_lt.mpr hle)⟩
    have hmin : ((Finset.univ.filter
        (fun i : Fin n => (cMark k a i).2 = true)).min' h).val = k.val := by
      apply le_antisymm
      · by_contra hcon
        have hlt : k.val <
            ((Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true)).min' h).val :=
          not_le.mp hcon
        have hjn : k.val < n := lt_of_lt_of_le hlt
          ((Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true)).min' h).isLt.le
        have hjs : (⟨k.val, hjn⟩ : Fin n) ∈
            Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true) :=
          (hmem ⟨k.val, hjn⟩).mpr le_rfl
        have hle := (Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true)).min'_le
          ⟨k.val, hjn⟩ hjs
        have hle' : ((Finset.univ.filter
            (fun i : Fin n => (cMark k a i).2 = true)).min' h).val ≤ (⟨k.val, hjn⟩ : Fin n).val :=
          Fin.le_def.mp hle
        have hjv : (⟨k.val, hjn⟩ : Fin n).val = k.val := rfl
        omega
      · exact (hmem _).mp
          ((Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true)).min'_mem h)
    have h1 : cFirstBar ⟨cMark k a, cMark_bounds k a, cMark_pairwise k a,
        fun i hi2 => cMark_bars0 k a i hi2⟩ =
        ((Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true)).min' h).castSucc := by
      simp only [cFirstBar, dite_eq_left h]
    rw [h1]
    apply Fin.ext
    simpa using hmin
  · have hkn : k.val = n := by
      by_contra hcon
      have hlt : k.val < n := lt_of_le_of_ne (Nat.le_of_lt_succ k.isLt) hcon
      have hmem : (⟨k.val, hlt⟩ : Fin n) ∈
          Finset.univ.filter (fun i : Fin n => (cMark k a i).2 = true) := by
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        have hnc : ¬ (⟨k.val, hlt⟩ : Fin n).val < k.val := by
          change ¬ k.val < k.val
          exact lt_irrefl k.val
        simp only [cMark, dite_eq_right hnc]
      exact h ⟨⟨k.val, hlt⟩, hmem⟩
    have hk_eq : k = Fin.last n := Fin.ext (hkn.trans (Fin.val_last n).symm)
    have h1 : cFirstBar ⟨cMark k a, cMark_bounds k a, cMark_pairwise k a,
        fun i hi2 => cMark_bars0 k a i hi2⟩ = Fin.last n := by
      simp only [cFirstBar, dite_eq_right h]
    rw [h1]
    exact hk_eq.symm

private noncomputable def cMags {n : ℕ} (e : CUnbarTail n) : ShiftDigits n :=
  fun i => ⟨(e.val i).1, by have h := e.property.1 i; omega⟩

private noncomputable def cSuffixEquiv (n : ℕ) : CUnbarTail n ≃ PointedC n where
  toFun e :=
    ⟨⟨cFirstBar e, cMags e⟩, fun i hi => congrArg Prod.fst ((cFirstBar_spec e).2 i hi)⟩
  invFun q :=
    ⟨cMark q.val.1 q.val.2, cMark_bounds q.val.1 q.val.2, cMark_pairwise q.val.1 q.val.2,
      fun i hi2 => cMark_bars0 q.val.1 q.val.2 i hi2⟩
  left_inv e := by
    apply Subtype.ext
    funext i
    change cMark (cFirstBar e) (cMags e) i = e.val i
    unfold cMark
    by_cases hi : i.val < (cFirstBar e).val
    · rw [dite_eq_left hi]
      have hb := (cFirstBar_spec e).1 i hi
      exact Prod.ext rfl hb.symm
    · rw [dite_eq_right hi]
      exact ((cFirstBar_spec e).2 i (not_lt.mp hi)).symm
  right_inv q := by
    obtain ⟨⟨k, a⟩, ha⟩ := q
    have hfb : cFirstBar ⟨cMark k a, cMark_bounds k a, cMark_pairwise k a,
        fun i hi2 => cMark_bars0 k a i hi2⟩ = k := mark_firstBar k a
    apply Subtype.ext
    refine Prod.ext hfb ?_
    funext i
    apply Fin.ext
    change (cMark k a i).1 = (a i).val
    unfold cMark
    by_cases hi : i.val < k.val
    · rw [dite_eq_left hi]
    · rw [dite_eq_right hi]
      exact (ha i (not_lt.mp hi)).symm

-- Tails with a constant bar tag and no further restriction.
private noncomputable def flatTagTailEquiv {n : ℕ} (R : Entry → Entry → Prop)
    (s : Bool) (plain : ∀ a b, R (a, s) (b, s)) :
    {e : Fin n → Entry // (∀ i, (e i).1 ≤ i.val + 1) ∧ Pairwise R e ∧ ∀ i, (e i).2 = s} ≃
      ((i : Fin n) → Fin (i.val + 2)) where
  toFun t i := ⟨(t.val i).1, by have h := t.property.1 i; omega⟩
  invFun a :=
    ⟨fun i => ((a i).val, s), fun i => Nat.le_of_lt_succ (a i).isLt,
      fun i j _ => plain (a i).val (a j).val, fun i => rfl⟩
  left_inv t := Subtype.ext (funext fun i => Prod.ext rfl (t.property.2.2 i).symm)
  right_inv a := by rfl

private theorem card_c_bar_tail (n : ℕ) : Nat.card (CBarTail n) = (n + 1)! := by
  rw [Nat.card_congr (flatTagTailEquiv CAllowed true (fun a b => by simp [CAllowed])),
    card_shifted_digits]

private theorem fiber_card_c {n : ℕ} (k : Fin (n + 1)) (i : Fin n) :
    Nat.card {m : Fin (i.val + 2) // (k.val ≤ i.val → m.val = 0)} =
      (if i.val < k.val then i.val + 2 else 1) := by
  by_cases hi : i.val < k.val
  · rw [ite_eq_left hi]
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv
      (fun m hcon => (not_le.mpr hi hcon).elim)), Nat.card_fin]
  · rw [ite_eq_right hi, Nat.card_eq_one_iff_unique]
    constructor
    · apply Subsingleton.intro
      intro x y
      apply Subtype.ext
      apply Fin.ext
      have hx := x.property (not_lt.mp hi)
      have hy := y.property (not_lt.mp hi)
      omega
    · exact ⟨⟨⟨0, by omega⟩, fun _ => rfl⟩⟩

private theorem prod_suffix_one (k n : ℕ) (hk : k ≤ n) :
    (∏ i ∈ Finset.range n, (if i < k then i + 2 else 1)) = (k + 1)! := by
  induction n, hk using Nat.le_induction with
  | base =>
    have hcongr : ∀ i ∈ Finset.range k, (if i < k then i + 2 else 1) = i + 2 :=
      fun i hi => ite_eq_left (Finset.mem_range.mp hi)
    rw [Finset.prod_congr rfl hcongr, prod_range_add_two]
  | succ n hkn ih =>
    have hgn : (if n < k then n + 2 else 1) = 1 := ite_eq_right (not_lt.mpr hkn)
    rw [Finset.prod_range_succ, ih, hgn, mul_one]

private theorem card_pointed_fiber_c {n : ℕ} (k : Fin (n + 1)) :
    Nat.card {a : ShiftDigits n // ∀ i, k.val ≤ i.val → (a i).val = 0} = (k.val + 1)! := by
  rw [Nat.card_congr (Equiv.subtypePiEquivPi (β := fun i : Fin n => Fin (i.val + 2))
      (p := fun (i : Fin n) (m : Fin (i.val + 2)) => k.val ≤ i.val → m.val = 0)),
    Nat.card_pi]
  trans ∏ i ∈ Finset.range n, (if i < k.val then i + 2 else 1)
  · rw [← Fin.prod_univ_eq_prod_range (fun i => if i < k.val then i + 2 else 1)]
    refine Finset.prod_congr rfl fun i _ => fiber_card_c k i
  · exact prod_suffix_one k.val n (Nat.le_of_lt_succ k.isLt)

private theorem card_c_unbar_tail (n : ℕ) :
    Nat.card (CUnbarTail n) = ∑ k ∈ Finset.range (n + 1), (k + 1)! := by
  rw [Nat.card_congr (cSuffixEquiv n),
    Nat.card_congr (Equiv.subtypeProdEquivSigmaSubtype
      (fun (k : Fin (n + 1)) (a : ShiftDigits n) => ∀ i, k.val ≤ i.val → (a i).val = 0)),
    Nat.card_sigma]
  rw [← Fin.sum_univ_eq_sum_range (fun i => (i + 1)!)]
  refine Finset.sum_congr rfl fun k _ => card_pointed_fiber_c k

private theorem c_closed (m : ℕ) :
    signedInvAvoidCount patternsC m = m ! + ∑ k ∈ Finset.range m, (k + 1)! := by
  cases m with
  | zero => simp [signedInvAvoidCount_zero]
  | succ n =>
    rw [count_eq_card patternsC CAllowed c_pair (n + 1),
      Nat.card_congr (consSplit CAllowed _ _ c_allowed_zero_false c_allowed_zero_true),
      Nat.card_sum, card_c_unbar_tail, card_c_bar_tail, add_comm]

private theorem sum_identity (m : ℕ) :
    m ! + ∑ k ∈ Finset.range m, (k + 1)! = 1 + ∑ j ∈ Finset.range m, (2 * j + 1) * j ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ (fun k => (k + 1)!) m,
      Finset.sum_range_succ (fun j => (2 * j + 1) * j !) m, Nat.factorial_succ]
    have h : (m + 1) * m ! + (∑ k ∈ Finset.range m, (k + 1)! + (m + 1) * m !) =
        (m ! + ∑ k ∈ Finset.range m, (k + 1)!) + (2 * m + 1) * m ! := by ring
    rw [h, ih]
    ring

private theorem c_count (n : ℕ) :
    signedInvAvoidCount patternsC n = 1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j ! := by
  rw [c_closed, sum_identity]

end signedInvSeq_wilf_and_count_b0b0_b00_0b1

open signedInvSeq_wilf_and_count_b0b0_b00_0b1 in
/-- **Wilf-equivalence and count for {0̄0̄, 0̄0, 01̄} (Lemma 2).** Write a length-2 signed pattern
as $\tau_1\tau_2$, where $00$, $01$ and $10$ record whether $|\tau_1|$ is equal to, smaller than
or larger than $|\tau_2|$ and a bar marks a barred letter, and write $|\bar I_n(B)|$ for the
number of signed inversion sequences of length $n$ avoiding every pattern of a set $B$ of such
patterns. Let $B = \lbrace \bar 0\bar 0, \bar 0 0, 0\bar 1 \rbrace$ and
$C = \lbrace \bar 0 0, \bar 0 1, 0\bar 1 \rbrace$. Then $B$ and $C$ are Wilf-equivalent, that is,
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and for every $n \ge 0$,
$$
|\bar I_n(B)| = 1 + \sum_{j=0}^{n-1} (2j + 1)\, j!.
$$

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 2 (`integers-2026-A74-lem-2`). -/
public theorem signedInvSeq_wilf_and_count_b0b0_b00_0b1 :
    signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} =
      signedInvAvoidCount {⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩} ∧
    ∀ n, signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} n =
        1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j !
    := by
  have hB : ∀ n, signedInvAvoidCount patternsB n =
      1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j ! := b_count
  have hC : ∀ n, signedInvAvoidCount patternsC n =
      1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j ! := c_count
  constructor
  · funext n
    have e1 : signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩} n =
        1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j ! := hB n
    have e2 : signedInvAvoidCount {⟨.eq, true, false⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩} n =
        1 + ∑ j ∈ Finset.range n, (2 * j + 1) * j ! := hC n
    rw [e1, e2]
  · exact hB

end MetaMathlibExt
