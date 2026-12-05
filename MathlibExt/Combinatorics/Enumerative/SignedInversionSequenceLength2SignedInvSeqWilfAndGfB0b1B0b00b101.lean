/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2


/-!
# Signed inversion sequences in class C12

We classify the avoiders in the three pattern sets of class C12 and show that each set has
`2 * n` avoiders at every positive length. The common counts give their Wilf-equivalences
and the identity `(1 - X) ^ 2 * F = 1 + X ^ 2` for the first generating function.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C12).
-/

namespace MetaMathlibExt

open Nat PowerSeries

namespace signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01

private abbrev Entry := ℕ × Bool

private def patterns : Fin 3 → Finset SignedPattern2
  | 0 => {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
      ⟨.lt, false, false⟩}
  | 1 => {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
      ⟨.eq, false, false⟩}
  | 2 => {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩,
      ⟨.eq, false, false⟩}

private def Allowed : Fin 3 → Entry → Entry → Prop
  | 0, x, y => ((x.2 = false ∨ y.2 = true) → y.1 ≤ x.1) ∧
      (x.2 = true → y.2 = true → x.1 ≠ y.1)
  | 1, x, y => ((x.2 = true ∨ y.2 = true) → y.1 ≤ x.1) ∧
      (x.2 = false → y.2 = false → x.1 ≠ y.1)
  | 2, x, y => (x.2 = true → y.1 ≤ x.1) ∧ (x.2 = false → x.1 ≠ y.1)

private def Good (c : Fin 3) {n : ℕ} (e : Fin n → Entry) : Prop :=
  (∀ i, (e i).1 ≤ i) ∧ ∀ i j, i < j → Allowed c (e i) (e j)

private abbrev Word (c : Fin 3) (n : ℕ) := {e : Fin n → Entry // Good c e}

private theorem pair_iff (c : Fin 3) (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉ patterns c ↔ Allowed c x y := by
  fin_cases c <;> cases hx : x.2 <;> cases hy : y.2 <;>
    simp [patterns, Allowed, hx, hy, SignedPattern2.mk.injEq, compare_lt_iff_lt]

private theorem good_iff (c : Fin 3) {n : ℕ} (e : Fin n → Entry) :
    Good c e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns c, ¬ SignedInvSeqContains e p := by
  refine and_congr_right' ?_
  constructor
  · rintro h p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair_iff c _ _).mpr (h i j hij)
    simpa only [ho, hi, hj] using hp
  · intro h i j hij
    exact (pair_iff c _ _).mp fun hp => h _ hp ⟨i, j, hij, rfl, rfl, rfl⟩

private theorem count_word (c : Fin 3) (n : ℕ) :
    signedInvAvoidCount (patterns c) n = Nat.card (Word c n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => (good_iff c e).symm)

private instance wordFinite (c : Fin 3) (n : ℕ) : Finite (Word c n) :=
  Finite.of_injective
    (fun (e : Word c n) (i : Fin n) =>
      ((⟨(e.val i).1, Nat.lt_succ_of_le (e.property.1 i)⟩ : Fin (i.val + 1)), (e.val i).2))
    (by
      intro e f h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun a => (a i).1.val) h) (congrArg (fun a => (a i).2) h))

private theorem first_zero {c : Fin 3} {n : ℕ} (e : Word c (n + 1)) :
    (e.val 0).1 = 0 := Nat.le_zero.mp (e.property.1 0)

private def raise {n : ℕ} (e : Word 2 n) : Word 2 (n + 1) := by
  refine ⟨Fin.cons (0, false) (fun i => ((e.val i).1 + 1, (e.val i).2)), ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simpa using Nat.add_le_add_right (e.property.1 i) 1
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simp [Allowed]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        simpa [Allowed] using e.property.2 i j (Fin.succ_lt_succ_iff.mp hij)

private theorem tail_positive {n : ℕ} (e : Word 2 (n + 1))
    (h : (e.val 0).2 = false) (i : Fin n) : 0 < (e.val i.succ).1 := by
  have hp := (e.property.2 0 i.succ (Fin.succ_pos i)).2 h
  rw [first_zero] at hp
  omega

private def lower {n : ℕ} (e : Word 2 (n + 1)) (h : (e.val 0).2 = false) : Word 2 n := by
  refine ⟨fun i => ((e.val i.succ).1 - 1, (e.val i.succ).2), ?_, ?_⟩
  · intro i
    have hb := e.property.1 i.succ
    simp only [Fin.val_succ] at hb
    exact Nat.sub_le_iff_le_add.mpr hb
  · intro i j hij
    have hp := e.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hi := tail_positive e h i
    have hj := tail_positive e h j
    constructor
    · intro hs
      exact Nat.sub_le_sub_right (hp.1 hs) 1
    · intro hs heq
      change (e.val i.succ).1 - 1 = (e.val j.succ).1 - 1 at heq
      exact hp.2 hs (by omega)

private def terminal {n : ℕ} (b : Bool) : Word 2 (n + 2) := by
  refine ⟨fun i => (0, if i = Fin.last (n + 1) then b else true), fun _ => Nat.zero_le _, ?_⟩
  intro i j hij
  have hi : i ≠ Fin.last (n + 1) := fun he => (Fin.le_last j).not_gt (he ▸ hij)
  simp [Allowed, hi]

private theorem barred_form {n : ℕ} (e : Word 2 (n + 2)) (h : (e.val 0).2 = true) :
    e = terminal (e.val (Fin.last (n + 1))).2 := by
  have hz (i : Fin (n + 2)) : (e.val i).1 = 0 := by
    rcases (Fin.zero_le i).eq_or_lt with hi | hi
    · simpa [← hi] using first_zero e
    · exact Nat.le_zero.mp ((e.property.2 0 i hi).1 h |>.trans (first_zero e).le)
  apply Subtype.ext
  funext i
  apply Prod.ext (hz i)
  by_cases hi : i = Fin.last (n + 1)
  · simp [terminal, hi]
  · have hlt : i < Fin.last (n + 1) := lt_of_le_of_ne (Fin.le_last i) hi
    have hp := (e.property.2 i (Fin.last (n + 1)) hlt).2
    have hs : (e.val i).2 = true := by
      cases hs : (e.val i).2
      · exact (hp hs ((hz i).trans (hz _).symm)).elim
      · rfl
    simp [terminal, hi, hs]

private def thirdMap (n : ℕ) : Word 2 (n + 1) ⊕ Bool → Word 2 (n + 2)
  | .inl e => raise e
  | .inr b => terminal b

private theorem third_bijective (n : ℕ) : Function.Bijective (thirdMap n) := by
  constructor
  · intro x y h
    cases x with
    | inl e =>
      cases y with
      | inl f =>
        congr 1
        apply Subtype.ext
        funext i
        have hi := congrArg (fun w => w.val i.succ) h
        apply Prod.ext
        · simpa [thirdMap, raise] using congrArg Prod.fst hi
        · simpa [thirdMap, raise] using congrArg Prod.snd hi
      | inr b =>
        have hi := congrArg (fun w => (w.val 0).2) h
        have hn : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
          intro hn
          have := congrArg Fin.val hn
          simp only [Fin.val_zero, Fin.val_last] at this
          omega
        simp [thirdMap, raise, terminal, hn] at hi
    | inr b =>
      cases y with
      | inl e =>
        have hi := congrArg (fun w => (w.val 0).2) h
        have hn : (0 : Fin (n + 2)) ≠ Fin.last (n + 1) := by
          intro hn
          have := congrArg Fin.val hn
          simp only [Fin.val_zero, Fin.val_last] at this
          omega
        simp [thirdMap, raise, terminal, hn] at hi
      | inr c =>
        congr 1
        simpa [thirdMap, terminal] using congrArg (fun w => (w.val (Fin.last (n + 1))).2) h
  · intro e
    cases hs : (e.val 0).2 with
    | false =>
      refine ⟨.inl (lower e hs), ?_⟩
      apply Subtype.ext
      funext i
      induction i using Fin.cases with
      | zero => exact Prod.ext (first_zero e).symm hs.symm
      | succ i =>
        apply Prod.ext
        · exact Nat.sub_add_cancel (tail_positive e hs i)
        · rfl
    | true => exact ⟨.inr (e.val (Fin.last (n + 1))).2, (barred_form e hs).symm⟩

private theorem third_count (n : ℕ) : signedInvAvoidCount (patterns 2) (n + 1) = 2 * (n + 1) := by
  induction n with
  | zero => exact signedInvAvoidCount_one _
  | succ n ih =>
    rw [count_word, ← Nat.card_congr (Equiv.ofBijective (thirdMap n) (third_bijective n)),
      Nat.card_sum, ← count_word, Nat.card_eq_fintype_card, Fintype.card_bool, ih]
    omega

private def marker {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : Bool :=
  decide (i.val + 1 = k.val)

private def threshold {n : ℕ} (k : Fin (n + 1)) (i : Fin n) : Bool :=
  decide (k.val ≤ i.val)

private theorem marker_injective (n : ℕ) : Function.Injective (@marker n) := by
  intro k l h
  apply Fin.ext
  by_cases hk : k.val = 0
  · by_contra hl
    have hlpos : 0 < l.val := by omega
    let i : Fin n := ⟨l.val - 1, by omega⟩
    have hi := congrArg (fun f => f i) h
    have hil : l = 0 := by simpa [marker, i, hk, Nat.sub_add_cancel hlpos] using hi
    have := congrArg Fin.val hil
    simp only [Fin.val_zero] at this
    omega
  · have hkpos : 0 < k.val := by omega
    let i : Fin n := ⟨k.val - 1, by omega⟩
    have hi := congrArg (fun f => f i) h
    simpa [marker, i, Nat.sub_add_cancel hkpos] using hi

private theorem marker_exists {n : ℕ} (s : Fin n → Bool)
    (h : ∀ i j, s i = true → s j = true → i = j) : ∃ k, marker k = s := by
  by_cases hs : ∃ i, s i = true
  · obtain ⟨i, hi⟩ := hs
    refine ⟨⟨i.val + 1, by omega⟩, funext fun j => ?_⟩
    cases hj : s j with
    | false =>
      have hne : j ≠ i := fun he => by simp [he, hi] at hj
      simp [marker, Fin.ext_iff] at hne ⊢
      omega
    | true => simp [marker, h j i hj hi]
  · refine ⟨0, funext fun i => ?_⟩
    have hi : s i = false := by
      cases hi : s i
      · rfl
      · exact (hs ⟨i, hi⟩).elim
    simp [marker, hi]

private theorem threshold_injective (n : ℕ) : Function.Injective (@threshold n) := by
  have hle (k l : Fin (n + 1)) (h : threshold k = threshold l) : k.val ≤ l.val := by
    by_contra hkl
    let i : Fin n := ⟨l.val, by omega⟩
    have hi := congrArg (fun f => f i) h
    simp [threshold, i, Nat.not_le.mpr (by omega : l.val < k.val)] at hi
  intro k l h
  exact Fin.ext (Nat.le_antisymm (hle k l h) (hle l k h.symm))

private theorem threshold_exists (n : ℕ) (s : Fin n → Bool)
    (h : ∀ i j, i < j → s i = true → s j = true) : ∃ k, threshold k = s := by
  induction n with
  | zero => exact ⟨0, funext fun i => i.elim0⟩
  | succ n ih =>
    cases hs : s 0 with
    | true =>
      refine ⟨0, funext fun i => ?_⟩
      have hi : s i = true := by
        rcases (Fin.zero_le i).eq_or_lt with hi | hi
        · simpa [← hi] using hs
        · exact h 0 i hi hs
      simp [threshold, hi]
    | false =>
      obtain ⟨k, hk⟩ := ih (fun i => s i.succ)
        (fun i j hij => h i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      refine ⟨k.succ, funext fun i => ?_⟩
      induction i using Fin.cases with
      | zero => simp [threshold, hs]
      | succ i => simpa [threshold] using congrArg (fun f => f i) hk

private theorem barred_zero {c : Fin 3} (hc : c = 0 ∨ c = 1) {n : ℕ}
    (e : Word c (n + 1)) (i : Fin (n + 1)) (hi : (e.val i).2 = true) :
    (e.val i).1 = 0 := by
  rcases (Fin.zero_le i).eq_or_lt with h | h
  · simpa [← h] using first_zero e
  · have hp := e.property.2 0 i h
    have hle : (e.val i).1 ≤ (e.val 0).1 := by
      rcases hc with rfl | rfl
      · exact hp.1 (Or.inr hi)
      · exact hp.1 (Or.inr hi)
    exact Nat.le_zero.mp (hle.trans (first_zero e).le)

private theorem first_unique {n : ℕ} (e : Word 0 (n + 1)) (i j : Fin (n + 1))
    (hi : (e.val i).2 = true) (hj : (e.val j).2 = true) : i = j := by
  have hn (i j : Fin (n + 1)) (hi : (e.val i).2 = true) (hj : (e.val j).2 = true)
      (hij : i < j) : False :=
    (e.property.2 i j hij).2 hi hj
      ((barred_zero (Or.inl rfl) e i hi).trans (barred_zero (Or.inl rfl) e j hj).symm)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hn i j hi hj hij).elim
  · exact hij
  · exact (hn j i hj hi hij).elim

private theorem first_plain_zero {n : ℕ} (e : Word 0 (n + 1))
    (hs : (e.val 0).2 = false) (i : Fin (n + 1)) : (e.val i).1 = 0 := by
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · simpa [← hi] using first_zero e
  · exact Nat.le_zero.mp ((e.property.2 0 i hi).1 (Or.inl hs) |>.trans (first_zero e).le)

private theorem first_tail_plain {n : ℕ} (e : Word 0 (n + 1))
    (hs : (e.val 0).2 = true) (i : Fin n) : (e.val i.succ).2 = false := by
  cases hi : (e.val i.succ).2
  · rfl
  · exact (Fin.succ_ne_zero i (first_unique e i.succ 0 hi hs)).elim

private theorem first_tail_bound {n : ℕ} (e : Word 0 (n + 1))
    (hs : (e.val 0).2 = true) (i : Fin n) : (e.val i.succ).1 ≤ 1 := by
  by_cases hi : i.val = 0
  · have hb := e.property.1 i.succ
    simpa [Fin.val_succ, hi] using hb
  · let j : Fin n := ⟨0, by omega⟩
    have hji : j.succ < i.succ := by simpa [Fin.lt_def, j] using (by omega : 0 < i.val)
    have hp := (e.property.2 j.succ i.succ hji).1 (Or.inl (first_tail_plain e hs j))
    exact hp.trans (by simpa [j] using e.property.1 j.succ)

private def firstMap (n : ℕ) (p : Bool × Fin (n + 1)) : Word 0 (n + 1) := by
  refine ⟨Fin.cons (0, p.1) (fun i => if p.1 then
    (if threshold p.2 i then 0 else 1, false) else (0, marker p.2 i)), ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      cases p.1
      · simp
      · simp only [Fin.cons_succ, ↓reduceIte, Fin.val_succ]
        split <;> simp
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => cases p.1 <;> simp [Allowed]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        have hij' := Fin.succ_lt_succ_iff.mp hij
        cases p.1
        · simp only [Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, Allowed]
          refine ⟨fun _ => le_rfl, ?_⟩
          intro hi hj
          simp only [marker, decide_eq_true_eq] at hi hj
          have := Fin.lt_def.mp hij'
          omega
        · simp only [Fin.cons_succ, ↓reduceIte]
          simp [Allowed, threshold]
          by_cases hi : p.2.val ≤ i.val
          · by_cases hj : p.2.val ≤ j.val
            · simp [hi, hj]
            · have := Fin.lt_def.mp hij'
              omega
          · simp [hi]
            split <;> simp

private theorem first_bijective (n : ℕ) : Function.Bijective (firstMap n) := by
  constructor
  · rintro ⟨b, k⟩ ⟨c, l⟩ h
    have hs : b = c := by simpa [firstMap] using congrArg (fun w => (w.val 0).2) h
    subst c
    congr 1
    cases b
    · apply marker_injective n
      funext i
      simpa [firstMap] using congrArg (fun w => (w.val i.succ).2) h
    · apply threshold_injective n
      funext i
      have hi := congrArg (fun w => decide ((w.val i.succ).1 = 0)) h
      simpa [firstMap] using hi
  · intro e
    cases hs : (e.val 0).2 with
    | false =>
      obtain ⟨k, hk⟩ := marker_exists (fun i : Fin n => (e.val i.succ).2)
        (fun i j hi hj => by simpa using first_unique e i.succ j.succ hi hj)
      refine ⟨(false, k), Subtype.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact Prod.ext (first_zero e).symm hs.symm
      | succ i => exact Prod.ext (first_plain_zero e hs i.succ).symm (congrFun hk i)
    | true =>
      obtain ⟨k, hk⟩ := threshold_exists n (fun i => decide ((e.val i.succ).1 = 0)) (by
        intro i j hij hi
        simp only [decide_eq_true_eq] at hi ⊢
        have hp := (e.property.2 i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)).1
          (Or.inl (first_tail_plain e hs i))
        omega)
      refine ⟨(true, k), Subtype.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact Prod.ext (first_zero e).symm hs.symm
      | succ i =>
        apply Prod.ext
        · change (if threshold k i then 0 else 1) = (e.val i.succ).1
          rw [congrFun hk i]
          have hb := first_tail_bound e hs i
          split <;> simp_all; omega
        · exact (first_tail_plain e hs i).symm

private theorem first_count (n : ℕ) : signedInvAvoidCount (patterns 0) (n + 1) = 2 * (n + 1) := by
  rw [count_word, ← Nat.card_congr (Equiv.ofBijective (firstMap n) (first_bijective n)),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin]

private theorem second_bar_head_zero {n : ℕ} (e : Word 1 (n + 1))
    (hs : (e.val 0).2 = true) (i : Fin (n + 1)) : (e.val i).1 = 0 := by
  rcases (Fin.zero_le i).eq_or_lt with hi | hi
  · simpa [← hi] using first_zero e
  · exact Nat.le_zero.mp ((e.property.2 0 i hi).1 (Or.inl hs) |>.trans (first_zero e).le)

private theorem second_plain_unique {n : ℕ} (e : Word 1 (n + 1))
    (hs : (e.val 0).2 = true) (i j : Fin (n + 1))
    (hi : (e.val i).2 = false) (hj : (e.val j).2 = false) : i = j := by
  have hn (i j : Fin (n + 1)) (hi : (e.val i).2 = false) (hj : (e.val j).2 = false)
      (hij : i < j) : False :=
    (e.property.2 i j hij).2 hi hj
      ((second_bar_head_zero e hs i).trans (second_bar_head_zero e hs j).symm)
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (hn i j hi hj hij).elim
  · exact hij
  · exact (hn j i hj hi hij).elim

private theorem second_signs {n : ℕ} (e : Word 1 (n + 1))
    (hs : (e.val 0).2 = false) (i j : Fin (n + 1)) (hij : i < j)
    (hi : (e.val i).2 = true) : (e.val j).2 = true := by
  have hjpos : 0 < j := lt_of_le_of_lt (Fin.zero_le i) hij
  have hz := barred_zero (Or.inr rfl) e i hi
  have hle := (e.property.2 i j hij).1 (Or.inl hi)
  have hzj : (e.val j).1 = 0 := Nat.le_zero.mp (hle.trans hz.le)
  cases hj : (e.val j).2
  · exact ((e.property.2 0 j hjpos).2 hs hj ((first_zero e).trans hzj.symm)).elim
  · rfl

private theorem second_prefix_value {n : ℕ} (e : Word 1 (n + 1))
    (hs : (e.val 0).2 = false) (i : Fin (n + 1)) (hi : (e.val i).2 = false) :
    (e.val i).1 = i.val := by
  have h : ∀ m, ∀ i : Fin (n + 1), i.val = m → (e.val i).2 = false → (e.val i).1 = i.val := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i him hi
      have hb := e.property.1 i
      by_contra hne
      have hlt : (e.val i).1 < i.val := by omega
      let j : Fin (n + 1) := ⟨(e.val i).1, lt_trans hlt i.isLt⟩
      have hji : j < i := hlt
      have hj : (e.val j).2 = false := by
        cases hj : (e.val j).2
        · rfl
        · have := second_signs e hs j i hji hj
          simp [hi] at this
      have hv := ih j.val (by omega) j rfl hj
      exact (e.property.2 j i hji).2 hj hi (by simpa [j] using hv)
  exact h i.val i rfl hi

private def secondMap (n : ℕ) (p : Bool × Fin (n + 1)) : Word 1 (n + 1) := by
  refine ⟨Fin.cons (0, p.1) (fun i => if p.1 then (0, !marker p.2 i) else
    (if threshold p.2 i then 0 else i.val + 1, threshold p.2 i)), ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      cases p.1
      · simp only [Fin.cons_succ, Bool.false_eq_true, ↓reduceIte, Fin.val_succ]
        split <;> simp
      · simp
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j =>
        cases p.1
        · simp [Allowed]
        · simp [Allowed]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        have hij' := Fin.lt_def.mp (Fin.succ_lt_succ_iff.mp hij)
        cases p.1
        · simp only [Fin.cons_succ, Bool.false_eq_true, ↓reduceIte]
          by_cases hi : p.2.val ≤ i.val <;> by_cases hj : p.2.val ≤ j.val <;>
            simp [Allowed, threshold, hi, hj] <;> omega
        · simp only [Fin.cons_succ, ↓reduceIte, Allowed]
          refine ⟨fun _ => le_rfl, ?_⟩
          intro hi hj
          change (!marker p.2 i) = false at hi
          change (!marker p.2 j) = false at hj
          have hi' : marker p.2 i = true := by cases hh : marker p.2 i <;> simp_all
          have hj' : marker p.2 j = true := by cases hh : marker p.2 j <;> simp_all
          simp only [marker, decide_eq_true_eq] at hi' hj'
          omega

private theorem second_bijective (n : ℕ) : Function.Bijective (secondMap n) := by
  constructor
  · rintro ⟨b, k⟩ ⟨c, l⟩ h
    have hs : b = c := by simpa [secondMap] using congrArg (fun w => (w.val 0).2) h
    subst c
    congr 1
    cases b
    · apply threshold_injective n
      funext i
      simpa [secondMap] using congrArg (fun w => (w.val i.succ).2) h
    · apply marker_injective n
      funext i
      simpa [secondMap] using congrArg (fun w => !(w.val i.succ).2) h
  · intro e
    cases hs : (e.val 0).2 with
    | false =>
      obtain ⟨k, hk⟩ := threshold_exists n (fun i => (e.val i.succ).2)
        (fun i j hij => second_signs e hs i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij))
      refine ⟨(false, k), Subtype.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact Prod.ext (first_zero e).symm hs.symm
      | succ i =>
        apply Prod.ext
        · change (if threshold k i then 0 else i.val + 1) = (e.val i.succ).1
          rw [congrFun hk i]
          cases hi : (e.val i.succ).2
          · exact (second_prefix_value e hs i.succ hi).symm
          · exact (barred_zero (Or.inr rfl) e i.succ hi).symm
        · exact congrFun hk i
    | true =>
      obtain ⟨k, hk⟩ := marker_exists (fun i : Fin n => !(e.val i.succ).2) (by
        intro i j hi hj
        change (!(e.val i.succ).2) = true at hi
        change (!(e.val j.succ).2) = true at hj
        have hi' : (e.val i.succ).2 = false := by cases hh : (e.val i.succ).2 <;> simp_all
        have hj' : (e.val j.succ).2 = false := by cases hh : (e.val j.succ).2 <;> simp_all
        simpa using second_plain_unique e hs i.succ j.succ hi' hj')
      refine ⟨(true, k), Subtype.ext (funext fun i => ?_)⟩
      induction i using Fin.cases with
      | zero => exact Prod.ext (first_zero e).symm hs.symm
      | succ i =>
        apply Prod.ext (second_bar_head_zero e hs i.succ).symm
        change (!marker k i) = (e.val i.succ).2
        simpa using congrArg Bool.not (congrFun hk i)

private theorem second_count (n : ℕ) : signedInvAvoidCount (patterns 1) (n + 1) = 2 * (n + 1) := by
  rw [count_word, ← Nat.card_congr (Equiv.ofBijective (secondMap n) (second_bijective n)),
    Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_fin]

end signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01

open signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01 in
/-- **Mansour–Safadi Theorem 3, class C12 (signed patterns 0̄1̄, 0̄0̄, 01̄, 01).** A signed
inversion sequence of length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1,
\dots, k - 1, \overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$,
$01$, $10$, each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as
$|\tau_1|$, $|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write
$\bar I_n(B)$ for the set of signed inversion sequences of length $n$ that avoid every pattern in
$B$, and $F_B(x) = \sum_{n \ge 0} |\bar I_n(B)|\,x^n$ in $\mathbb{Q}[[x]]$. Let
$B_1 = \{\bar 0\bar 1, \bar 0\bar 0, 0\bar 1, 01\}$, $B_2 = \{\bar 0\bar 1, \bar 0 1, 0\bar 1, 00\}$
and $B_3 = \{\bar 0\bar 1, \bar 0 1, 0\bar 0, 00\}$. Then
$|\bar I_n(B_1)| = |\bar I_n(B_2)| = |\bar I_n(B_3)|$ for every $n \ge 0$, and
$(1 - x)^2\,F_{B_1}(x) = 1 + x^2$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C12) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b0b1_b0b0_0b1_01 :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    ((1 - X) ^ 2) * signedInvAvoidGF {⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.lt, false, false⟩} =
      1 + X ^ 2
    := by
  refine ⟨?_, ?_, ?_⟩
  · funext n
    cases n with
    | zero => simp only [signedInvAvoidCount_zero]
    | succ n => exact (first_count n).trans (second_count n).symm
  · funext n
    cases n with
    | zero => simp only [signedInvAvoidCount_zero]
    | succ n => exact (second_count n).trans (third_count n).symm
  · let F := signedInvAvoidGF (patterns 0)
    change ((1 - X) ^ 2) * F = 1 + X ^ 2
    have expand : ((1 - X) ^ 2) * F = F - (X * F + X * F) + X * (X * F) := by ring
    rw [expand, pow_two]
    ext n
    rcases n with _ | _ | _ | n
    · norm_num only [map_add, map_sub, coeff_zero_X_mul, F, coeff_signedInvAvoidGF,
        signedInvAvoidCount_zero, coeff_one, ite_true, sub_zero, add_zero]
    · norm_num [coeff_succ_X_mul, coeff_zero_X_mul, F, coeff_signedInvAvoidGF,
        signedInvAvoidCount_zero, first_count, coeff_one, coeff_X]
    · norm_num [coeff_succ_X_mul, coeff_zero_X_mul, F, coeff_signedInvAvoidGF,
        signedInvAvoidCount_zero, first_count, coeff_one, coeff_X]
    · norm_num [coeff_succ_X_mul, F, coeff_signedInvAvoidGF, first_count, coeff_one, coeff_X]
      ring


end MetaMathlibExt
