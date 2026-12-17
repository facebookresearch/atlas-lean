/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Logic.Equiv.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38

/-!
# Signed inversion sequences avoiding three signed patterns

The two avoidance counts are equal. Their generating-function identity follows from
class C38 by toggling bars and partitioning the first avoidance class by its last entry.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 1.
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

private abbrev patterns (o : Ordering) : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨o, true, false⟩, ⟨.lt, false, false⟩}

private def Valid (o : Ordering) {n : ℕ} (e : Fin n → ℕ × Bool) : Prop :=
  (∀ i, (e i).1 ≤ i) ∧ ∀ i j, i < j →
    ((e i).2 = (e j).2 → (e j).1 ≤ (e i).1) ∧
    ((e i).2 = true → (e j).2 = false → compare (e i).1 (e j).1 ≠ o)

private abbrev Word (o : Ordering) (n : ℕ) := {e : Fin n → ℕ × Bool // Valid o e}

private theorem valid_iff (o : Ordering) {n : ℕ} (e : Fin n → ℕ × Bool) :
    Valid o e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns o, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns o ↔
        ((e i).2 = (e j).2 → (e j).1 ≤ (e i).1) ∧
        ((e i).2 = true → (e j).2 = false → compare (e i).1 (e j).1 ≠ o) := by
    cases (e i).2 <;> cases (e j).2 <;>
      simp [patterns, SignedPattern2.mk.injEq, compare_lt_iff_lt]
  constructor
  · rintro ⟨bound, h⟩
    refine ⟨bound, ?_⟩
    rintro p hp ⟨i, j, hij, hc, hi, hj⟩
    exact (pair i j).mpr (h i j hij) (by simpa only [hc, hi, hj] using hp)
  · rintro ⟨bound, avoids⟩
    exact ⟨bound, fun i j hij => (pair i j).mp fun hp =>
      avoids _ hp ⟨i, j, hij, rfl, rfl, rfl⟩⟩

private theorem count_eq (o : Ordering) (n : ℕ) :
    signedInvAvoidCount (patterns o) n = Nat.card (Word o n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => (valid_iff o e).symm)

private instance wordFinite (o : Ordering) (n : ℕ) : Finite (Word o n) :=
  Finite.of_injective
    (fun (w : Word o n) (i : Fin n) =>
      ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.1 i)⟩ : Fin (i.val + 1)), (w.val i).2))
    (by
      intro u v h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h))

private theorem first_zero (o : Ordering) {n : ℕ} (w : Word o (n + 1))
    (i : Fin (n + 1)) (h : (w.val i).2 = (w.val 0).2) : (w.val i).1 = 0 := by
  have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.1 0)
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · simpa [← hi] using hz
  · exact Nat.le_zero.mp ((w.property.2 0 i hi).1 h.symm |>.trans hz.le)

private theorem plain_zero {n : ℕ} (w : Word .lt n) (i : Fin n)
    (hi : (w.val i).2 = false) : (w.val i).1 = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.1 0)
    rcases (Fin.zero_le i).eq_or_lt with h | h
    · simpa [← h] using hz
    · cases hb : (w.val 0).2
      · exact first_zero .lt w i (hi.trans hb.symm)
      · have hle := (w.property.2 0 i h).2 hb hi
        change ¬ compare (w.val 0).1 (w.val i).1 = Ordering.lt at hle
        simp only [compare_lt_iff_lt, not_lt] at hle
        exact Nat.le_zero.mp (hle.trans hz.le)

private theorem decreasing {n : ℕ} (w : Word .lt n) (i j : Fin n) (hij : i < j)
    (hi : (w.val i).2 = true) : (w.val j).1 ≤ (w.val i).1 := by
  cases hj : (w.val j).2
  · rw [plain_zero w j hj]
    exact Nat.zero_le _
  · exact (w.property.2 i j hij).1 (hi.trans hj.symm)

private def toggle {n : ℕ} (e : Fin n → ℕ × Bool) (i : Fin n) : ℕ × Bool :=
  ((e i).1, !(e i).2)

private theorem toggle_involutive {n : ℕ} (e : Fin n → ℕ × Bool) : toggle (toggle e) = e := by
  funext i
  simp [toggle]

private abbrev c38 : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

private theorem toggle_valid {n : ℕ} (e : Fin n → ℕ × Bool) :
    Valid .lt e ↔ (∀ i, (toggle e i).1 ≤ i) ∧
      ∀ p ∈ c38, ¬ SignedInvSeqContains (toggle e) p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, !(e i).2, !(e j).2⟩ ∉ c38 ↔
        (((e i).2 = true ∨ (e j).2 = false) → (e j).1 ≤ (e i).1) ∧
        ((e i).2 = false → (e j).2 = false → (e i).1 ≤ (e j).1) := by
    cases (e i).2 <;> cases (e j).2 <;>
      simp [c38, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt,
        le_antisymm_iff, and_comm]
  constructor
  · intro h
    let w : Word .lt n := ⟨e, h⟩
    refine ⟨h.1, ?_⟩
    rintro p hp ⟨i, j, hij, hc, hi, hj⟩
    simp only [toggle] at hc hi hj
    apply (pair i j).mpr ?_ (by simpa only [hc, hi, hj] using hp)
    constructor
    · rintro (hi | hj)
      · exact decreasing w i j hij hi
      · change (w.val j).1 ≤ (w.val i).1
        simp [plain_zero w j hj]
    · intro hi hj
      change (w.val i).1 ≤ (w.val j).1
      simp [plain_zero w i hi, plain_zero w j hj]
  · rintro ⟨bound, avoids⟩
    have hpair (i j : Fin n) (hij : i < j) :=
      (pair i j).mp fun hp => avoids _ hp ⟨i, j, hij, rfl, rfl, rfl⟩
    refine ⟨bound, fun i j hij => ⟨?_, ?_⟩⟩
    · intro hs
      cases hi : (e i).2
      · exact (hpair i j hij).1 (Or.inr (hs.symm.trans hi))
      · exact (hpair i j hij).1 (Or.inl hi)
    · intro hi hj
      change ¬ compare (e i).1 (e j).1 = Ordering.lt
      simpa only [compare_lt_iff_lt, not_lt] using (hpair i j hij).1 (Or.inl hi)

private theorem count_c38 (n : ℕ) :
    signedInvAvoidCount (patterns .lt) n = signedInvAvoidCount c38 n := by
  rw [count_eq, signedInvAvoidCount]
  apply Nat.card_congr
  exact {
    toFun := fun w => ⟨toggle w.val, (toggle_valid w.val).mp w.property⟩
    invFun := fun w => ⟨toggle w.val, (toggle_valid (toggle w.val)).mpr
      (by simpa only [toggle_involutive] using w.property)⟩
    left_inv := fun w => Subtype.ext (toggle_involutive w.val)
    right_inv := fun w => Subtype.ext (toggle_involutive w.val) }

private abbrev last {o : Ordering} {n : ℕ} (w : Word o (n + 1)) := w.val (Fin.last n)

private theorem valid_lt_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    Valid .lt e ↔ (∀ i, (e i).1 ≤ i) ∧ (∀ i, (e i).2 = false → (e i).1 = 0) ∧
      ∀ i j, i < j → (e i).2 = true → (e j).1 ≤ (e i).1 := by
  constructor
  · intro h
    exact ⟨h.1, plain_zero ⟨e, h⟩, decreasing ⟨e, h⟩⟩
  · rintro ⟨bound, zero, dec⟩
    refine ⟨bound, fun i j hij => ⟨?_, ?_⟩⟩
    · intro hs
      cases hi : (e i).2
      · simp [zero i hi, zero j (hs.symm.trans hi)]
      · exact dec i j hij hi
    · intro hi _
      change ¬ compare (e i).1 (e j).1 = Ordering.lt
      simpa only [compare_lt_iff_lt, not_lt] using dec i j hij hi

private def Separated (b : Bool) {n : ℕ} (w : Word .eq n) : Prop :=
  (∀ i, (w.val i).2 = b → 0 < (w.val i).1) ∧
    ∀ i, (w.val i).2 ≠ b → (w.val i).1 = 0

private theorem separated_last {n : ℕ} (w : Word .eq (n + 1)) (b : Bool)
    (hp : 0 < (last w).1) (hb : (last w).2 = b) : Separated b w := by
  have pos (i : Fin (n + 1)) (hi : (w.val i).2 = b) : 0 < (w.val i).1 := by
    rcases (Fin.le_last i).lt_or_eq with hij | rfl
    · exact hp.trans_le ((w.property.2 i _ hij).1 (hi.trans hb.symm))
    · exact hp
  have hfirst : (w.val 0).2 ≠ b := by
    intro h
    exact (Nat.ne_of_gt (pos 0 h)) (Nat.le_zero.mp (w.property.1 0))
  refine ⟨pos, fun i hi => first_zero .eq w i ?_⟩
  cases b <;> cases hx : (w.val i).2 <;> cases hz : (w.val 0).2 <;> simp_all

private theorem separated_zero {n : ℕ} (w : Word .eq (n + 1))
    (hz : (last w).1 = 0) (hb : (last w).2 = false) : Separated true w := by
  have pos (i : Fin (n + 1)) (hi : (w.val i).2 = true) : 0 < (w.val i).1 := by
    rcases (Fin.le_last i).lt_or_eq with hij | rfl
    · have h := (w.property.2 i _ hij).2 hi hb
      change ¬ compare (w.val i).1 (last w).1 = Ordering.eq at h
      simpa [compare_eq_iff_eq, hz, Nat.pos_iff_ne_zero] using h
    · simp_all
  have hfirst : (w.val 0).2 = false := by
    cases h : (w.val 0).2
    · rfl
    · exact ((Nat.ne_of_gt (pos 0 h)) (Nat.le_zero.mp (w.property.1 0))).elim
  refine ⟨pos, fun i hi => first_zero .eq w i ?_⟩
  simpa [hfirst] using hi

private def liftEntry (b : Bool) (x : ℕ × Bool) : ℕ × Bool :=
  (if x.2 then x.1 + 1 else 0, if x.2 then b else !b)

private def lowerEntry (b : Bool) (x : ℕ × Bool) : ℕ × Bool :=
  (x.1 - 1, x.2 == b)

private def raiseWord {n : ℕ} (b : Bool) (w : Word .lt n) : Word .eq (n + 1) := by
  refine ⟨Fin.cons (0, !b) (fun i => liftEntry b (w.val i)), ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      cases hi : (w.val i).2 <;> simp [liftEntry, hi, w.property.1]
  · intro i
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        intro _
        cases b <;> cases hj : (w.val j).2 <;>
          simp [liftEntry, hj]
    | succ i =>
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        intro hij
        have hdec := decreasing w i j (Fin.succ_lt_succ_iff.mp hij)
        cases b <;> cases hi : (w.val i).2 <;> cases hj : (w.val j).2 <;>
          simp_all [liftEntry]

private theorem separated_raise {n : ℕ} (b : Bool) (w : Word .lt n) :
    Separated b (raiseWord b w) := by
  constructor <;> intro i <;> induction i using Fin.cases with
  | zero => simp [raiseWord]
  | succ i =>
    cases b <;> cases hi : (w.val i).2 <;> simp [raiseWord, liftEntry, hi]

private def lowerWord {n : ℕ} (b : Bool) (w : Word .eq (n + 1))
    (h : Separated b w) : Word .lt n := by
  refine ⟨fun i => lowerEntry b (w.val i.succ), (valid_lt_iff _).mpr ⟨?_, ?_, ?_⟩⟩
  · intro i
    exact Nat.sub_le_of_le_add (w.property.1 i.succ)
  · intro i
    cases b <;> cases hi : (w.val i.succ).2 <;>
      simp_all [lowerEntry, h.2]
  · intro i j hij hi
    have hs := (w.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)).1
    cases b <;> cases hbi : (w.val i.succ).2 <;> cases hbj : (w.val j.succ).2 <;>
      simp_all [lowerEntry, h.2] <;> omega

private theorem lower_raise {n : ℕ} (b : Bool) (w : Word .lt n) :
    lowerWord b (raiseWord b w) (separated_raise b w) = w := by
  apply Subtype.ext
  funext i
  apply Prod.ext <;> cases b <;> cases hi : (w.val i).2 <;>
    simp [lowerWord, raiseWord, lowerEntry, liftEntry, hi, plain_zero w i]

private theorem raise_lower {n : ℕ} (b : Bool) (w : Word .eq (n + 1))
    (h : Separated b w) : raiseWord b (lowerWord b w h) = w := by
  have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.1 0)
  have hb : (w.val 0).2 ≠ b := fun hb => (Nat.ne_of_gt (h.1 0 hb)) hz
  apply Subtype.ext
  funext i
  induction i using Fin.cases with
  | zero =>
    apply Prod.ext <;> cases b <;> cases hi : (w.val 0).2 <;> simp_all [raiseWord]
  | succ i =>
    apply Prod.ext <;> cases b <;> cases hi : (w.val i.succ).2 <;>
      simp_all [raiseWord, lowerWord, liftEntry, lowerEntry, h.2] <;>
      have hp := h.1 i.succ hi <;> omega

private def dropLast {o : Ordering} {n : ℕ} (w : Word o (n + 1)) : Word o n :=
  ⟨Fin.init w.val, fun i => w.property.1 i.castSucc,
    fun i j hij => w.property.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

private theorem separated_drop {n : ℕ} (b : Bool) (w : Word .eq (n + 1))
    (h : Separated b w) : Separated b (dropLast w) :=
  ⟨fun i => h.1 i.castSucc, fun i => h.2 i.castSucc⟩

private def appendZero {o : Ordering} {n : ℕ} (w : Word o n) (b : Bool)
    (h : ∀ i, (w.val i).2 = true → b = false → compare (w.val i).1 0 ≠ o) :
    Word o (n + 1) := by
  refine ⟨Fin.snoc w.val (0, b), ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using w.property.1 i
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        exact ⟨fun _ => Nat.zero_le _, h i⟩
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i => simpa using w.property.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)

private def appendBar {n : ℕ} (w : Word .eq n) : Word .eq (n + 1) :=
  appendZero w true (by simp)

private def appendPlain {n : ℕ} (w : Word .lt n) : Word .lt (n + 1) :=
  appendZero w false (by simp [compare_lt_iff_lt])

private def appendSeparated {n : ℕ} (w : Word .eq n) (h : Separated true w) :
    Word .eq (n + 1) :=
  appendZero w false (by
    intro i hi _
    change ¬ compare (w.val i).1 0 = Ordering.eq
    simpa only [compare_eq_iff_eq] using (Nat.ne_of_gt (h.1 i hi)))

private theorem drop_append {o : Ordering} {n : ℕ} (w : Word o n) (b : Bool)
    (h : ∀ i, (w.val i).2 = true → b = false → compare (w.val i).1 0 ≠ o) :
    dropLast (appendZero w b h) = w := by
  apply Subtype.ext
  simp only [dropLast, appendZero]
  exact Fin.init_snoc (α := fun _ => ℕ × Bool) (0, b) w.val

private theorem append_drop {o : Ordering} {n : ℕ} (w : Word o (n + 1)) (b : Bool)
    (h : ∀ i, ((dropLast w).val i).2 = true → b = false →
      compare ((dropLast w).val i).1 0 ≠ o) (hb : last w = (0, b)) :
    appendZero (dropLast w) b h = w := by
  apply Subtype.ext
  change Fin.snoc (Fin.init w.val) (0, b) = w.val
  rw [← hb, Fin.snoc_init_self]

private abbrev Barred (n : ℕ) := {w : Word .lt (n + 1) // (last w).2 = true}

private theorem card_barred (n : ℕ) :
    Nat.card (Word .lt (n + 1)) = Nat.card (Barred n) + Nat.card (Word .lt n) := by
  classical
  let equiv : {w : Word .lt (n + 1) // ¬ (last w).2 = true} ≃ Word .lt n :=
    { toFun := fun w => dropLast w.val
      invFun := fun w => ⟨appendPlain w, by simp [last, appendPlain, appendZero]⟩
      left_inv := fun w => by
        have hb : (last w.val).2 = false := by simpa using w.property
        exact Subtype.ext (append_drop w.val false (by simp [compare_lt_iff_lt])
          (Prod.ext (plain_zero w.val _ hb) hb))
      right_inv := fun w => drop_append w false (by simp [compare_lt_iff_lt]) }
  rw [← Nat.card_congr (Equiv.sumCompl (fun w : Word .lt (n + 1) => (last w).2 = true)),
    Nat.card_sum, Nat.card_congr equiv]

private abbrev ZeroLast (n : ℕ) := {w : Word .eq (n + 2) // (last w).1 = 0}

private abbrev PosLast (n : ℕ) := {w : Word .eq (n + 2) // ¬ (last w).1 = 0}

private abbrev ZeroSign (b : Bool) (n : ℕ) := {w : ZeroLast n // (last w.val).2 = b}

private abbrev PosSign (b : Bool) (n : ℕ) := {w : PosLast n // (last w.val).2 = b}

private def zeroBarEquiv (n : ℕ) : ZeroSign true n ≃ Word .eq (n + 1) where
  toFun w := dropLast w.val.val
  invFun w := ⟨⟨appendBar w, by simp [last, appendBar, appendZero]⟩,
    by simp [last, appendBar, appendZero]⟩
  left_inv w := Subtype.ext (Subtype.ext
    (append_drop w.val.val true (by simp) (Prod.ext w.val.property w.property)))
  right_inv w := drop_append w true (by simp)

private def positiveEquiv (b : Bool) (n : ℕ) : PosSign b n ≃ Barred n where
  toFun w := ⟨lowerWord b w.val.val
    (separated_last w.val.val b (Nat.pos_of_ne_zero w.val.property) w.property), by
    change ((last w.val.val).2 == b) = true
    simp [w.property]⟩
  invFun w := ⟨⟨raiseWord b w.val, by
    change ¬ (liftEntry b (last w.val)).1 = 0
    simp [liftEntry, w.property]⟩, by
    change (liftEntry b (last w.val)).2 = b
    simp [liftEntry, w.property]⟩
  left_inv w := Subtype.ext (Subtype.ext (raise_lower b w.val.val
    (separated_last w.val.val b (Nat.pos_of_ne_zero w.val.property) w.property)))
  right_inv w := Subtype.ext (lower_raise b w.val)

private def zeroPlainEquiv (n : ℕ) : ZeroSign false n ≃ Word .lt n where
  toFun w := lowerWord true (dropLast w.val.val)
    (separated_drop true w.val.val (separated_zero w.val.val w.val.property w.property))
  invFun w := ⟨⟨appendSeparated (raiseWord true w) (separated_raise true w), by
    simp [last, appendSeparated, appendZero]⟩, by
    simp [last, appendSeparated, appendZero]⟩
  left_inv w := by
    have h := separated_drop true w.val.val
      (separated_zero w.val.val w.val.property w.property)
    have hr := raise_lower true (dropLast w.val.val) h
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change Fin.snoc (α := fun _ => ℕ × Bool)
      (raiseWord true (lowerWord true (dropLast w.val.val) h)).val (0, false) = _
    rw [hr]
    have heq : last w.val.val = (0, false) := Prod.ext w.val.property w.property
    change Fin.snoc (Fin.init w.val.val.val) (0, false) = _
    rw [← heq, Fin.snoc_init_self]
  right_inv w := by
    apply Subtype.ext
    simpa only [appendSeparated, dropLast, appendZero, lowerWord, Fin.init_snoc] using
      congrArg Subtype.val (lower_raise true w)

private theorem card_first (n : ℕ) :
    Nat.card (Word .eq (n + 2)) = Nat.card (Word .eq (n + 1)) +
      Nat.card (Word .lt n) + 2 * Nat.card (Barred n) := by
  classical
  have hz : Nat.card (ZeroLast n) =
      Nat.card (ZeroSign true n) + Nat.card (ZeroSign false n) := by
    have hc : Nat.card {w : ZeroLast n // ¬ (last w.val).2 = true} =
        Nat.card (ZeroSign false n) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [← Nat.card_congr (Equiv.sumCompl (fun w : ZeroLast n => (last w.val).2 = true)),
      Nat.card_sum, hc]
  have hp : Nat.card (PosLast n) =
      Nat.card (PosSign true n) + Nat.card (PosSign false n) := by
    have hc : Nat.card {w : PosLast n // ¬ (last w.val).2 = true} =
        Nat.card (PosSign false n) :=
      Nat.card_congr (Equiv.subtypeEquivRight fun _ => by simp)
    rw [← Nat.card_congr (Equiv.sumCompl (fun w : PosLast n => (last w.val).2 = true)),
      Nat.card_sum, hc]
  rw [← Nat.card_congr (Equiv.sumCompl (fun w : Word .eq (n + 2) => (last w).1 = 0)),
    Nat.card_sum]
  change Nat.card (ZeroLast n) + Nat.card (PosLast n) = _
  rw [hz, hp, Nat.card_congr (zeroBarEquiv n), Nat.card_congr (zeroPlainEquiv n),
    Nat.card_congr (positiveEquiv true n), Nat.card_congr (positiveEquiv false n)]
  omega

private theorem second_gf :
    (1 - 3 * X + X ^ 2) * signedInvAvoidGF (patterns .lt) = 1 - X := by
  have hgf : signedInvAvoidGF (patterns .lt) = signedInvAvoidGF c38 := by
    ext n
    simp only [coeff_signedInvAvoidGF, count_c38]
  rw [hgf]
  exact signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_01.2

private theorem recurrence_second (n : ℕ) :
    signedInvAvoidCount (patterns .lt) (n + 2) + signedInvAvoidCount (patterns .lt) n =
      3 * signedInvAvoidCount (patterns .lt) (n + 1) := by
  let F := signedInvAvoidGF (patterns .lt)
  have h : F - (X * F + X * F + X * F) + X * (X * F) = 1 - X := by
    calc
      _ = (1 - 3 * X + X ^ 2) * F := by ring
      _ = _ := second_gf
  have hc := congrArg (coeff (R := ℚ) (n + 1 + 1)) h
  simp only [map_add, map_sub, coeff_signedInvAvoidGF, coeff_succ_X_mul, coeff_one,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, and_self, ↓reduceIte, coeff_X,
    Nat.add_eq_right, sub_self, F] at hc
  have hr : (signedInvAvoidCount (patterns .lt) (n + 2) : ℚ) +
      signedInvAvoidCount (patterns .lt) n =
        3 * signedInvAvoidCount (patterns .lt) (n + 1) := by linarith
  exact_mod_cast hr

private theorem count_equal : signedInvAvoidCount (patterns .eq) =
    signedInvAvoidCount (patterns .lt) := by
  funext n
  induction n with
  | zero => exact (signedInvAvoidCount_zero _).trans (signedInvAvoidCount_zero _).symm
  | succ n ih =>
    cases n with
    | zero => exact (signedInvAvoidCount_one _).trans (signedInvAvoidCount_one _).symm
    | succ n =>
      change signedInvAvoidCount (patterns .eq) (n + 2) =
        signedInvAvoidCount (patterns .lt) (n + 2)
      have h₁ := card_first n
      have h₂ := card_barred n
      simp only [← count_eq] at h₁ h₂
      have h₃ := recurrence_second n
      change signedInvAvoidCount (patterns .eq) (n + 1) =
        signedInvAvoidCount (patterns .lt) (n + 1) at ih
      omega

/-- **Mansour–Safadi Lemma 1 (signed patterns 0̄1̄, 0̄0, 01).** A signed inversion sequence of
length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1, \dots, k - 1,
\overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$, $01$, $10$,
each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as $|\tau_1|$,
$|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write $\bar I_n(B)$ for the
set of signed inversion sequences of length $n$ that avoid every pattern in $B$, and
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)|\,x^n$ in $\mathbb{Q}[[x]]$. Let
$B_1 = \{\bar 0\bar 1, \bar 0 0, 01\}$ and $B_2 = \{\bar 0\bar 1, \bar 0 1, 01\}$. Then
$|\bar I_n(B_1)| = |\bar I_n(B_2)|$ for every $n \ge 0$, and $(1 - 3x + x^2)\,F_{B_1}(x) = 1 - x$,
that is, $F_{B_1}(x) = (1 - x)/(1 - 3x + x^2)$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Lemma 1 (`integers-2026-A74-lem-1`). -/
public theorem signedInvSeq_wilf_and_gf_b0b1_b00_01 :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩} ∧
    (1 - 3 * X + X ^ 2) * signedInvAvoidGF {⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, false⟩} = 1 - X
    := by
  constructor
  · exact count_equal
  · have hgf : signedInvAvoidGF (patterns .eq) = signedInvAvoidGF (patterns .lt) := by
      ext n
      simp only [coeff_signedInvAvoidGF, count_equal]
    change (1 - 3 * X + X ^ 2) * signedInvAvoidGF (patterns .eq) = 1 - X
    rw [hgf]
    exact second_gf

end

end MetaMathlibExt
