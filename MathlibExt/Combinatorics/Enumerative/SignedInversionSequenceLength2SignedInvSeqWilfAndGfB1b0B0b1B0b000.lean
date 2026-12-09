/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Data.Sym.NatCard
import Mathlib.RingTheory.PowerSeries.WellKnown


/-!
# Signed inversion sequences in class C30

This module proves the five-family Wilf-equivalence and generating-function identity.
The first two families satisfy the same counting recurrence. Retagging at the largest
barred magnitude relates the first and fourth families, and flipping bars relates the fourth
and fifth. The third family is counted by separating all-zero words from decreasing barred
suffixes and applying the multiset counting formula.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C30).
-/

namespace MetaMathlibExt

open Nat PowerSeries

private abbrev B₁ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, false, false⟩}

private structure Form₁ {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  bars : ∀ i j, (e i).2 = true → (e j).2 = true → i = j
  plain : ∀ i j, (e i).2 = false → (e j).2 = false → (e i).1 = (e j).1 → i = j

private theorem form₁_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    Form₁ e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ B₁, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ B₁ ↔
        ¬ ((e i).2 = true ∧ (e j).2 = true) ∧
        ((e i).2 = false → (e j).2 = false → (e i).1 ≠ (e j).1) := by
    cases (e i).2 <;> cases (e j).2 <;>
      simp [B₁, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]; omega
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair i j).mpr ⟨fun hb => hij.ne (h.bars i j hb.1 hb.2),
      fun hi hj he => hij.ne (h.plain i j hi hj he)⟩
    simpa only [ho, hi, hj] using hp
  · rintro ⟨hb, ha⟩
    have hp (i j : Fin n) (hij : i < j) :=
      (pair i j).mp fun hm => ha _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
    refine ⟨hb, ?_, ?_⟩
    · intro i j hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((hp i j hij).1 ⟨hi, hj⟩).elim
      · exact hij
      · exact ((hp j i hij).1 ⟨hj, hi⟩).elim
    · intro i j hi hj he
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((hp i j hij).2 hi hj he).elim
      · exact hij
      · exact ((hp j i hij).2 hj hi he.symm).elim

private abbrev Word₁ (n : ℕ) := {e : Fin n → ℕ × Bool // Form₁ e}

private instance (n : ℕ) : Finite (Word₁ n) := by
  apply Finite.of_injective (fun (w : Word₁ n) (i : Fin n) =>
    ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.bound i)⟩ : Fin (i.val + 1)),
      (w.val i).2))
  intro u v h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h)

private def HasBar₁ {n : ℕ} (w : Word₁ n) : Prop := ∃ i, (w.val i).2 = true

private def diagonal₁ (n : ℕ) : Word₁ n :=
  ⟨fun i => (i.val, false), fun _ => le_rfl, by simp,
    fun i j _ _ h => Fin.ext h⟩

private theorem no_bar₁ {n : ℕ} (w : Word₁ n) (h : ¬ HasBar₁ w) : w = diagonal₁ n := by
  have hp (i : Fin n) : (w.val i).2 = false := by
    cases he : (w.val i).2
    · rfl
    · exact (h ⟨i, he⟩).elim
  have hid : ∀ m, ∀ i : Fin n, i.val = m → (w.val i).1 = m := by
    intro m
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro i hi
      have hb : (w.val i).1 ≤ m := hi ▸ w.property.bound i
      by_contra he
      have hlt : (w.val i).1 < m := lt_of_le_of_ne hb he
      let j : Fin n := ⟨(w.val i).1, by omega⟩
      have hj := ih j.val hlt j rfl
      have hij := w.property.plain j i (hp j) (hp i) hj
      have hv := congrArg Fin.val hij
      dsimp [j] at hv
      omega
  apply Subtype.ext
  funext i
  exact Prod.ext (hid i.val i rfl) (hp i)

private def drop₁ {n : ℕ} (w : Word₁ (n + 1)) : Word₁ n :=
  ⟨Fin.init w.val, fun i => w.property.bound i.castSucc,
    fun i j hi hj => Fin.castSucc_injective n (w.property.bars i.castSucc j.castSucc hi hj),
    fun i j hi hj he => Fin.castSucc_injective n (w.property.plain i.castSucc j.castSucc hi hj he)⟩

private abbrev Extension₁ {n : ℕ} (w : Word₁ n) :=
  {a : Fin (n + 1) × Bool //
    (a.2 = true → ¬ HasBar₁ w) ∧
    (a.2 = false → ∀ i, (w.val i).2 = false → (w.val i).1 ≠ a.1.val)}

private def snoc₁ {n : ℕ} (w : Word₁ n) (a : Extension₁ w) : Word₁ (n + 1) := by
  refine ⟨Fin.snoc w.val (a.val.1.val, a.val.2), ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using Nat.le_of_lt_succ a.val.1.isLt
    | cast i => simpa using w.property.bound i
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro hi hj
        exact (a.property.1 hi ⟨j, hj⟩).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro hi hj
        exact (a.property.1 hj ⟨i, hi⟩).elim
      | cast j => simpa using w.property.bars i j
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro hi hj he
        exact (a.property.2 hi j hj he.symm).elim
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last, Fin.snoc_castSucc]
        intro hi hj he
        exact (a.property.2 hj i hi he).elim
      | cast j => simpa using w.property.plain i j

private def extension₁ {n : ℕ} (w : Word₁ (n + 1)) : Extension₁ (drop₁ w) :=
  ⟨(⟨(w.val (Fin.last n)).1, Nat.lt_succ_of_le (w.property.bound (Fin.last n))⟩,
    (w.val (Fin.last n)).2), fun h ⟨i, hi⟩ =>
      Fin.castSucc_ne_last i (w.property.bars i.castSucc (Fin.last n) hi h),
    fun h i hi he => Fin.castSucc_ne_last i
      (w.property.plain i.castSucc (Fin.last n) hi h he)⟩

private def snocEquiv₁ (n : ℕ) : (Σ w : Word₁ n, Extension₁ w) ≃ Word₁ (n + 1) where
  toFun w := snoc₁ w.1 w.2
  invFun w := ⟨drop₁ w, extension₁ w⟩
  left_inv w := by
    rcases w with ⟨w, a⟩
    have hd : drop₁ (snoc₁ w a) = w := by
      apply Subtype.ext
      exact Fin.init_snoc (α := fun _ => ℕ × Bool) _ w.val
    apply Sigma.ext hd
    apply (Subtype.heq_iff_coe_eq (fun x => by dsimp only; rw [hd])).mpr
    apply Prod.ext
    · apply Fin.ext
      simp [extension₁, snoc₁]
    · simp [extension₁, snoc₁]
  right_inv w := by
    apply Subtype.ext
    exact Fin.snoc_init_self w.val

open scoped Classical in
private def plainSet₁ {n : ℕ} (w : Word₁ n) : Finset (Fin (n + 1)) :=
  (Finset.univ.filter fun i => (w.val i).2 = false).image
    (fun i => ⟨(w.val i).1, by have := w.property.bound i; omega⟩)

private theorem mem_plainSet₁ {n : ℕ} (w : Word₁ n) (a : Fin (n + 1)) :
    a ∈ plainSet₁ w ↔ ∃ i, (w.val i).2 = false ∧ (w.val i).1 = a.val := by
  classical
  simp only [plainSet₁, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
    true_and, Fin.ext_iff]

open scoped Classical in
private theorem plainSet₁_card {n : ℕ} (w : Word₁ n) :
    (plainSet₁ w).card = if HasBar₁ w then n - 1 else n := by
  classical
  have himage : (plainSet₁ w).card = (Finset.univ.filter fun i => (w.val i).2 = false).card := by
    apply Finset.card_image_iff.mpr
    intro i hi j hj he
    exact w.property.plain i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (congrArg Fin.val he)
  rw [himage]
  by_cases h : HasBar₁ w
  · obtain ⟨i, hi⟩ := h
    have hs : (Finset.univ.filter fun j => (w.val j).2 = false) = Finset.univ.erase i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
      constructor
      · intro hj
        exact ⟨fun he => by simp [he, hi] at hj, trivial⟩
      · rintro ⟨hne, _⟩
        cases hj : (w.val j).2
        · rfl
        · exact (hne (w.property.bars j i hj hi)).elim
    rw [ite_eq_left (show HasBar₁ w from ⟨i, hi⟩), hs,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin]
  · have hs : (Finset.univ.filter fun j => (w.val j).2 = false) = Finset.univ := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases hj : (w.val j).2
      · rfl
      · exact (h ⟨j, hj⟩).elim
    simp [h, hs]

open scoped Classical in
private theorem extension₁_card {n : ℕ} (w : Word₁ n) :
    Nat.card (Extension₁ w) = if HasBar₁ w then 2 else n + 2 := by
  classical
  let Missing := {a : Fin (n + 1) // a ∉ plainSet₁ w}
  have hc : Nat.card Missing = n + 1 - (plainSet₁ w).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype_compl, Fintype.card_fin,
      Fintype.card_coe]
  by_cases h : HasBar₁ w
  · let f : Extension₁ w ≃ Missing :=
      { toFun := fun a => ⟨a.val.1, fun ha => by
          obtain ⟨i, hi, he⟩ := (mem_plainSet₁ w _).mp ha
          have hb : a.val.2 = false := by
            cases hb : a.val.2
            · rfl
            · exact (a.property.1 hb h).elim
          exact a.property.2 hb i hi he⟩
        invFun := fun a => ⟨(a.val, false), by simp, fun _ i hi he =>
          a.property ((mem_plainSet₁ w a.val).mpr ⟨i, hi, he⟩)⟩
        left_inv := fun a => by
          apply Subtype.ext
          refine Prod.ext rfl ?_
          cases hb : a.val.2
          · rfl
          · exact (a.property.1 hb h).elim
        right_inv := fun _ => rfl }
    rw [Nat.card_congr f, hc, plainSet₁_card, ite_eq_left h, ite_eq_left h]
    have hn : 0 < n := by obtain ⟨i, _⟩ := h; exact Nat.zero_lt_of_lt i.isLt
    omega
  · let f : (Fin (n + 1) ⊕ Missing) ≃ Extension₁ w :=
      { toFun := Sum.elim
          (fun a => ⟨(a, true), fun _ => h, by simp⟩)
          (fun a => ⟨(a.val, false), by simp, fun _ i hi he =>
            a.property ((mem_plainSet₁ w a.val).mpr ⟨i, hi, he⟩)⟩)
        invFun := fun a => if hb : a.val.2 = true then Sum.inl a.val.1 else
          Sum.inr ⟨a.val.1, fun ha => by
            obtain ⟨i, hi, he⟩ := (mem_plainSet₁ w _).mp ha
            exact a.property.2 (Bool.eq_false_iff.mpr hb) i hi he⟩
        left_inv := fun a => by cases a <;> simp
        right_inv := fun a => by
          apply Subtype.ext
          by_cases hb : a.val.2 = true
          · simp only [dite_eq_left hb, Sum.elim_inl]
            exact Prod.ext rfl hb.symm
          · simp only [dite_eq_right hb, Sum.elim_inr]
            exact Prod.ext rfl (Bool.eq_false_iff.mpr hb).symm }
    rw [← Nat.card_congr f, Nat.card_sum, Nat.card_fin, hc, plainSet₁_card, ite_eq_right h,
      ite_eq_right h]
    omega

private theorem count₁_recurrence (n : ℕ) :
    signedInvAvoidCount B₁ (n + 1) = 2 * signedInvAvoidCount B₁ n + n := by
  classical
  let : Fintype (Word₁ n) := Fintype.ofFinite _
  have hc (m : ℕ) : signedInvAvoidCount B₁ m = Nat.card (Word₁ m) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => (form₁_iff e).symm)
  have hn : Nat.card {w : Word₁ n // ¬ HasBar₁ w} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun u v => Subtype.ext ((no_bar₁ u.val u.property).trans
      (no_bar₁ v.val v.property).symm)⟩, ⟨⟨diagonal₁ n, by simp [HasBar₁, diagonal₁]⟩⟩⟩
  have hs : ∑ w : Word₁ n, (if HasBar₁ w then 0 else n) = n := by
    rw [Finset.sum_ite]
    simp only [Finset.sum_const_zero, zero_add, Finset.sum_const, smul_eq_mul]
    have hcard : (Finset.univ.filter fun w : Word₁ n => ¬ HasBar₁ w).card = 1 := by
      simpa [Nat.card_eq_fintype_card, Fintype.card_subtype] using hn
    rw [hcard, one_mul]
  rw [hc, hc, ← Nat.card_congr (snocEquiv₁ n), Nat.card_sigma]
  simp_rw [extension₁_card]
  have hi (w : Word₁ n) : (if HasBar₁ w then 2 else n + 2) =
      2 + if HasBar₁ w then 0 else n := by split_ifs <;> omega
  simp_rw [hi]
  rw [Finset.sum_add_distrib, hs]
  simp [Nat.card_eq_fintype_card, mul_comm]

private abbrev B₂ : Finset SignedPattern2 :=
  {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private structure Form₂ {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  plain : ∀ i, (e i).2 = false → (e i).1 = 0
  bars : ∀ i j, (e i).2 = true → (e j).2 = true → (e i).1 = (e j).1

private theorem form₂_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    Form₂ e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ B₂, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ B₂ ↔
        ((e j).2 = false → (e j).1 ≤ (e i).1) ∧
        ((e i).2 = true → (e j).2 = true → (e i).1 = (e j).1) := by
    cases (e i).2 <;> cases (e j).2 <;>
      simp [B₂, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]; omega
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair i j).mpr ⟨fun hj => by simp [h.plain j hj], h.bars i j⟩
    simpa only [ho, hi, hj] using hp
  · rintro ⟨hb, ha⟩
    have hp (i j : Fin n) (hij : i < j) :=
      (pair i j).mp fun hm => ha _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
    refine ⟨hb, ?_, ?_⟩
    · intro j hj
      cases n with
      | zero => exact j.elim0
      | succ n =>
        have hz : (e 0).1 = 0 := Nat.le_zero.mp (hb 0)
        by_cases he : j = 0
        · simpa [he] using hz
        · exact Nat.le_zero.mp (((hp 0 j (Fin.pos_iff_ne_zero.mpr he)).1 hj).trans hz.le)
    · intro i j hi hj
      rcases lt_trichotomy i j with hij | hij | hij
      · exact (hp i j hij).2 hi hj
      · simp [hij]
      · exact ((hp j i hij).2 hj hi).symm

private abbrev Word₂ (n : ℕ) := {e : Fin n → ℕ × Bool // Form₂ e}

private instance (n : ℕ) : Finite (Word₂ n) := by
  apply Finite.of_injective (fun (w : Word₂ n) (i : Fin n) =>
    ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.bound i)⟩ : Fin (i.val + 1)),
      (w.val i).2))
  intro u v h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h)

private def HasBar₂ {n : ℕ} (w : Word₂ n) : Prop := ∃ i, (w.val i).2 = true

open scoped Classical in
private noncomputable def value₂ {n : ℕ} (w : Word₂ n) : ℕ :=
  if h : HasBar₂ w then (w.val h.choose).1 else 0

private theorem value₂_bound {n : ℕ} (w : Word₂ n) : value₂ w ≤ n := by
  classical
  unfold value₂
  split_ifs with h
  · exact (w.property.bound h.choose).trans (Nat.le_of_lt h.choose.isLt)
  · exact Nat.zero_le n

private theorem bar_value₂ {n : ℕ} (w : Word₂ n) (i : Fin n)
    (hi : (w.val i).2 = true) : (w.val i).1 = value₂ w := by
  classical
  have h : HasBar₂ w := ⟨i, hi⟩
  simpa only [value₂, dite_eq_left h] using w.property.bars i h.choose hi h.choose_spec

private def zero₂ (n : ℕ) : Word₂ n :=
  ⟨fun _ => (0, false), fun _ => Nat.zero_le _, fun _ _ => rfl, by simp⟩

private theorem no_bar₂ {n : ℕ} (w : Word₂ n) (h : ¬ HasBar₂ w) : w = zero₂ n := by
  apply Subtype.ext
  funext i
  have hi : (w.val i).2 = false := by
    cases he : (w.val i).2
    · rfl
    · exact (h ⟨i, he⟩).elim
  exact Prod.ext (w.property.plain i hi) hi

private theorem value_zero₂ (n : ℕ) : value₂ (zero₂ n) = 0 := by
  simp [value₂, HasBar₂, zero₂]

private def snoc₂ {n : ℕ} (w : Word₂ n) (a : ℕ × Bool) (ha : a.1 ≤ n)
    (hplain : a.2 = false → a.1 = 0)
    (hbar : ∀ i, (w.val i).2 = true → a.2 = true → (w.val i).1 = a.1) :
    Word₂ (n + 1) := by
  refine ⟨Fin.snoc w.val a, ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using ha
    | cast i => simpa using w.property.bound i
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hplain
    | cast i => simpa using w.property.plain i
  · intro i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simpa using fun hi hj => (hbar j hj hi).symm
    | cast i =>
      induction j using Fin.lastCases with
      | last => simpa using hbar i
      | cast j => simpa using w.property.bars i j

private def drop₂ {n : ℕ} (w : Word₂ (n + 1)) : Word₂ n :=
  ⟨Fin.init w.val, fun i => w.property.bound i.castSucc,
    fun i => w.property.plain i.castSucc,
    fun i j => w.property.bars i.castSucc j.castSucc⟩

private noncomputable def append₂ {n : ℕ} (w : Word₂ n) (b : Bool) : Word₂ (n + 1) :=
  snoc₂ w (if b then value₂ w else 0, b)
    (by cases b <;> simp [value₂_bound w]) (by cases b <;> simp)
    (by intro i hi hb; change b = true at hb; subst b; exact bar_value₂ w i hi)

private def extra₂ {n : ℕ} (i : Fin n) : Word₂ (n + 1) :=
  snoc₂ (zero₂ n) (i.val + 1, true) (by omega) (by simp)
    (by intro j hj; exact (Bool.false_ne_true hj).elim)

private theorem drop_append₂ {n : ℕ} (w : Word₂ n) (b : Bool) :
    drop₂ (append₂ w b) = w := by
  apply Subtype.ext
  exact Fin.init_snoc (α := fun _ => ℕ × Bool) _ w.val

private theorem drop_extra₂ {n : ℕ} (i : Fin n) : drop₂ (extra₂ i) = zero₂ n := by
  apply Subtype.ext
  exact Fin.init_snoc (α := fun _ => ℕ × Bool) _ (zero₂ n).val

private theorem append₂_injective {n : ℕ} :
    Function.Injective (fun wb : Word₂ n × Bool => append₂ wb.1 wb.2) := by
  intro u v h
  have hw : u.1 = v.1 := by
    simpa only [drop_append₂] using congrArg drop₂ h
  have hb : u.2 = v.2 := by
    simpa [append₂, snoc₂] using congrArg (fun w => (w.val (Fin.last n)).2) h
  exact Prod.ext hw hb

private noncomputable def encode₂ (n : ℕ) : (Word₂ n × Bool) ⊕ Fin n → Word₂ (n + 1) :=
  Sum.elim (fun wb => append₂ wb.1 wb.2) extra₂

private theorem encode₂_injective (n : ℕ) : Function.Injective (encode₂ n) := by
  intro u v h
  cases u with
  | inl u =>
    cases v with
    | inl v => exact congrArg Sum.inl (append₂_injective h)
    | inr v =>
      have hw : u.1 = zero₂ n := by
        simpa only [encode₂, Sum.elim_inl, Sum.elim_inr, drop_append₂, drop_extra₂]
          using congrArg drop₂ h
      have hm := congrArg (fun w : Word₂ (n + 1) => (w.val (Fin.last n)).1) h
      simp [encode₂, append₂, extra₂, snoc₂, hw, value_zero₂] at hm
  | inr u =>
    cases v with
    | inl v =>
      have hw : v.1 = zero₂ n := by
        simpa only [encode₂, Sum.elim_inl, Sum.elim_inr, drop_append₂, drop_extra₂]
          using congrArg drop₂ h.symm
      have hm := congrArg (fun w : Word₂ (n + 1) => (w.val (Fin.last n)).1) h.symm
      simp [encode₂, append₂, extra₂, snoc₂, hw, value_zero₂] at hm
    | inr v =>
      apply congrArg Sum.inr
      apply Fin.ext
      have hm := congrArg (fun w : Word₂ (n + 1) => (w.val (Fin.last n)).1) h
      simpa [encode₂, extra₂, snoc₂] using hm

private theorem encode₂_surjective (n : ℕ) : Function.Surjective (encode₂ n) := by
  classical
  intro w
  let v := drop₂ w
  let a := w.val (Fin.last n)
  have ha : a.1 ≤ n := w.property.bound (Fin.last n)
  have hp : a.2 = false → a.1 = 0 := w.property.plain (Fin.last n)
  have hs (u : Word₂ (n + 1)) (hu : drop₂ u = v)
      (hl : u.val (Fin.last n) = a) : u = w := by
    apply Subtype.ext
    have hv : Fin.init u.val = Fin.init w.val := congrArg Subtype.val hu
    calc
      u.val = Fin.snoc (Fin.init u.val) (u.val (Fin.last n)) := (Fin.snoc_init_self _).symm
      _ = w.val := by rw [hv, hl]; exact Fin.snoc_init_self _
  by_cases hb : HasBar₂ v
  · refine ⟨Sum.inl (v, a.2), ?_⟩
    change append₂ v a.2 = w
    apply hs
    · exact drop_append₂ _ _
    simp only [append₂, snoc₂, Fin.snoc_last]
    refine Prod.ext ?_ rfl
    cases he : a.2
    · simpa [he] using (hp he).symm
    · simp only [ite_true]
      obtain ⟨i, hi⟩ := hb
      exact (bar_value₂ v i hi).symm.trans
        (w.property.bars i.castSucc (Fin.last n) hi he)
  · have hv : v = zero₂ n := no_bar₂ v hb
    by_cases hz : a.1 = 0
    · refine ⟨Sum.inl (v, a.2), ?_⟩
      change append₂ v a.2 = w
      apply hs
      · exact drop_append₂ _ _
      simp only [append₂, snoc₂, Fin.snoc_last]
      refine Prod.ext ?_ rfl
      simp [hv, value_zero₂, hz]
    · have ht : a.2 = true := by cases he : a.2 <;> simp_all
      let i : Fin n := ⟨a.1 - 1, by omega⟩
      refine ⟨Sum.inr i, ?_⟩
      change extra₂ i = w
      apply hs
      · exact (drop_extra₂ i).trans hv.symm
      · simp only [extra₂, snoc₂, Fin.snoc_last]
        refine Prod.ext ?_ ht.symm
        dsimp [i]
        omega

private theorem count₂_recurrence (n : ℕ) :
    signedInvAvoidCount B₂ (n + 1) = 2 * signedInvAvoidCount B₂ n + n := by
  have hc (m : ℕ) : signedInvAvoidCount B₂ m = Nat.card (Word₂ m) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => (form₂_iff e).symm)
  rw [hc, hc, ← Nat.card_congr (Equiv.ofBijective (encode₂ n)
    ⟨encode₂_injective n, encode₂_surjective n⟩), Nat.card_sum, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.card_fin]
  omega

private theorem wilf₄₅ :
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩,
          ⟨.gt, false, true⟩} := by
  funext n
  let flip : (Fin n → ℕ × Bool) ≃ (Fin n → ℕ × Bool) :=
    { toFun := fun e i => ((e i).1, !(e i).2)
      invFun := fun e i => ((e i).1, !(e i).2)
      left_inv := fun e => by funext i; simp
      right_inv := fun e => by funext i; simp }
  apply Nat.card_congr (Equiv.subtypeEquiv flip ?_)
  intro e
  have hc (p : SignedPattern2) : SignedInvSeqContains (flip e) p ↔
      SignedInvSeqContains e ⟨p.ord, !p.bar₁, !p.bar₂⟩ := by
    constructor
    · rintro ⟨i, j, hij, ho, hi, hj⟩
      refine ⟨i, j, hij, ho, ?_, ?_⟩
      · simpa only [flip, Equiv.coe_fn_mk, Bool.not_not] using congrArg Bool.not hi
      · simpa only [flip, Equiv.coe_fn_mk, Bool.not_not] using congrArg Bool.not hj
    · rintro ⟨i, j, hij, ho, hi, hj⟩
      refine ⟨i, j, hij, ho, ?_, ?_⟩
      · simpa only [flip, Equiv.coe_fn_mk, Bool.not_not] using congrArg Bool.not hi
      · simpa only [flip, Equiv.coe_fn_mk, Bool.not_not] using congrArg Bool.not hj
  change ((∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ _, ¬ SignedInvSeqContains e p) ↔
    ((∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ _, ¬ SignedInvSeqContains (flip e) p)
  simp only [hc]
  simp [Finset.insert_comm, and_comm, and_left_comm]

private theorem wilf₁₂ : signedInvAvoidCount B₁ = signedInvAvoidCount B₂ := by
  funext n
  induction n with
  | zero => rw [signedInvAvoidCount_zero, signedInvAvoidCount_zero]
  | succ n ih => rw [count₁_recurrence, count₂_recurrence, ih]

private theorem gf₁ : ((1 - X) ^ 2 * (1 - 2 * X)) * signedInvAvoidGF B₁ =
    1 - 2 * X + 2 * X ^ 2 := by
  let F := signedInvAvoidGF B₁
  let K : ℚ⟦X⟧ := mk fun n => ((n + 1 : ℕ) : ℚ)
  have hK : K * (1 - X) ^ 2 = 1 := by
    simpa [K, Nat.choose_one_right, Nat.add_comm] using
      (mk_add_choose_mul_one_sub_pow_eq_one ℚ 1)
  have hF : (1 - 2 * X) * F = 1 + X * (X * K) := by
    have he : (1 - 2 * X) * F = F - 2 * (X * F) := by ring
    rw [he]
    ext n
    cases n with
    | zero =>
      simp only [map_sub, map_add, coeff_ofNat_mul, coeff_zero_X_mul, F,
        coeff_signedInvAvoidGF, signedInvAvoidCount_zero, Nat.cast_one, coeff_one,
        ite_true, mul_zero, sub_zero, add_zero]
    | succ n =>
      simp only [map_sub, map_add, coeff_ofNat_mul, coeff_succ_X_mul, F,
        coeff_signedInvAvoidGF, coeff_one, Nat.succ_ne_zero, ite_false, zero_add]
      have h : (signedInvAvoidCount B₁ (n + 1) : ℚ) =
          2 * (signedInvAvoidCount B₁ n : ℚ) + n := by
        exact_mod_cast count₁_recurrence n
      cases n with
      | zero => rw [coeff_zero_X_mul]; norm_num only [Nat.cast_zero] at h; linarith
      | succ n =>
        simp only [coeff_succ_X_mul, K, coeff_mk, Nat.cast_add, Nat.cast_one]
        norm_num only [Nat.cast_add, Nat.cast_one] at h
        linarith
  change ((1 - X) ^ 2 * (1 - 2 * X)) * F = _
  calc
    _ = (1 - X) ^ 2 * ((1 - 2 * X) * F) := by ring
    _ = (1 - X) ^ 2 + X ^ 2 * (K * (1 - X) ^ 2) := by rw [hF]; ring
    _ = _ := by rw [hK]; ring

private abbrev B₄ : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}

private structure Form₄ {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  bars : ∀ i j, (e i).2 = true → (e j).2 = true → (e i).1 = (e j).1 → i = j
  plain : ∀ i j, (e i).2 = false → (e j).2 = false → (e i).1 = (e j).1 → i = j
  separate : ∀ i j, (e i).2 = true → (e j).2 = false → (e i).1 ≤ (e j).1

private theorem form₄_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    Form₄ e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ B₄, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ B₄ ↔
        ((e i).2 = (e j).2 → (e i).1 ≠ (e j).1) ∧
        ((e i).2 = true → (e j).2 = false → (e i).1 ≤ (e j).1) ∧
        ((e i).2 = false → (e j).2 = true → (e j).1 ≤ (e i).1) := by
    cases (e i).2 <;> cases (e j).2 <;>
      simp [B₄, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair i j).mpr ?_ (by simpa only [ho, hi, hj] using hp)
    refine ⟨?_, h.separate i j, fun hi hj => h.separate j i hj hi⟩
    intro ht he
    cases hb : (e i).2
    · exact hij.ne (h.plain i j hb (ht ▸ hb) he)
    · exact hij.ne (h.bars i j hb (ht ▸ hb) he)
  · rintro ⟨hb, ha⟩
    have hp (i j : Fin n) (hij : i < j) :=
      (pair i j).mp fun hm => ha _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
    have hinj (i j : Fin n) (ht : (e i).2 = (e j).2) (he : (e i).1 = (e j).1) : i = j := by
      rcases lt_trichotomy i j with hij | hij | hij
      · exact ((hp i j hij).1 ht he).elim
      · exact hij
      · exact ((hp j i hij).1 ht.symm he.symm).elim
    refine ⟨hb, fun i j hi hj => hinj i j (hi.trans hj.symm),
      fun i j hi hj => hinj i j (hi.trans hj.symm), ?_⟩
    intro i j hi hj
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (hp i j hij).2.1 hi hj
    · simp [hij]
    · exact (hp j i hij).2.2 hj hi

private abbrev Word₄ (n : ℕ) := {e : Fin n → ℕ × Bool // Form₄ e}

private def HasBar₄ {n : ℕ} (w : Word₄ n) : Prop := ∃ i, (w.val i).2 = true

open scoped Classical in
private noncomputable def value₁ {n : ℕ} (w : Word₁ n) : ℕ :=
  if h : HasBar₁ w then (w.val h.choose).1 else 0

private theorem bar_value₁ {n : ℕ} (w : Word₁ n) (i : Fin n)
    (hi : (w.val i).2 = true) : (w.val i).1 = value₁ w := by
  classical
  have h : HasBar₁ w := ⟨i, hi⟩
  rw [value₁, dite_eq_left h, w.property.bars i h.choose hi h.choose_spec]

open scoped Classical in
private def barValues₄ {n : ℕ} (w : Word₄ n) : Finset ℕ :=
  (Finset.univ.filter fun i => (w.val i).2 = true).image (fun i => (w.val i).1)

private theorem mem_barValues₄ {n : ℕ} (w : Word₄ n) (a : ℕ) :
    a ∈ barValues₄ w ↔ ∃ i, (w.val i).2 = true ∧ (w.val i).1 = a := by
  classical
  simp only [barValues₄, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]

private theorem barValues₄_nonempty {n : ℕ} (w : Word₄ n) (h : HasBar₄ w) :
    (barValues₄ w).Nonempty := by
  obtain ⟨i, hi⟩ := h
  exact ⟨(w.val i).1, (mem_barValues₄ w _).mpr ⟨i, hi, rfl⟩⟩

open scoped Classical in
private noncomputable def value₄ {n : ℕ} (w : Word₄ n) : ℕ :=
  if h : HasBar₄ w then (barValues₄ w).max' (barValues₄_nonempty w h) else 0

private theorem value₄_witness {n : ℕ} (w : Word₄ n) (h : HasBar₄ w) :
    ∃ i, (w.val i).2 = true ∧ (w.val i).1 = value₄ w := by
  classical
  rw [value₄, dite_eq_left h]
  exact (mem_barValues₄ w _).mp (Finset.max'_mem _ _)

private theorem bar_le_value₄ {n : ℕ} (w : Word₄ n) (i : Fin n)
    (hi : (w.val i).2 = true) : (w.val i).1 ≤ value₄ w := by
  classical
  have h : HasBar₄ w := ⟨i, hi⟩
  rw [value₄, dite_eq_left h]
  exact Finset.le_max' _ _ ((mem_barValues₄ w _).mpr ⟨i, hi, rfl⟩)

private theorem value₄_le_plain {n : ℕ} (w : Word₄ n) (h : HasBar₄ w) (j : Fin n)
    (hj : (w.val j).2 = false) : value₄ w ≤ (w.val j).1 := by
  obtain ⟨i, hi, he⟩ := value₄_witness w h
  exact he ▸ w.property.separate i j hi hj

open scoped Classical in
private noncomputable def mark₁₄ {n : ℕ} (w : Word₁ n) (i : Fin n) : ℕ × Bool :=
  ((w.val i).1, decide (HasBar₁ w ∧ ((w.val i).1 < value₁ w ∨ (w.val i).2 = true)))

private theorem mark₁₄_bar {n : ℕ} (w : Word₁ n) (i : Fin n) :
    (mark₁₄ w i).2 = true ↔
      HasBar₁ w ∧ ((w.val i).1 < value₁ w ∨ (w.val i).2 = true) := by
  classical
  simp [mark₁₄]

private theorem mark₁₄_plain {n : ℕ} (w : Word₁ n) (i : Fin n)
    (hi : (mark₁₄ w i).2 = false) : (w.val i).2 = false := by
  cases hb : (w.val i).2
  · rfl
  · have ht := (mark₁₄_bar w i).mpr ⟨⟨i, hb⟩, Or.inr hb⟩
    simp [hi] at ht

private noncomputable def to₄ {n : ℕ} (w : Word₁ n) : Word₄ n := by
  refine ⟨mark₁₄ w, w.property.bound, ?_, ?_, ?_⟩
  · intro i j hi hj he
    have hai := (mark₁₄_bar w i).mp hi
    have haj := (mark₁₄_bar w j).mp hj
    change (w.val i).1 = (w.val j).1 at he
    cases hbi : (w.val i).2 <;> cases hbj : (w.val j).2
    · exact w.property.plain i j hbi hbj he
    · have hvi := hai.2.resolve_right (by simp [hbi])
      have hvj := bar_value₁ w j hbj
      omega
    · have hvj := haj.2.resolve_right (by simp [hbj])
      have hvi := bar_value₁ w i hbi
      omega
    · exact w.property.bars i j hbi hbj
  · intro i j hi hj he
    exact w.property.plain i j (mark₁₄_plain w i hi) (mark₁₄_plain w j hj) he
  · intro i j hi hj
    obtain ⟨hb, hlt | hbar⟩ := (mark₁₄_bar w i).mp hi
    all_goals
      have hjv : value₁ w ≤ (w.val j).1 := by
        by_contra h
        have ht := (mark₁₄_bar w j).mpr ⟨hb, Or.inl (by omega)⟩
        simp [hj] at ht
    · exact hlt.le.trans hjv
    · exact (bar_value₁ w i hbar).le.trans hjv

open scoped Classical in
private noncomputable def mark₄₁ {n : ℕ} (w : Word₄ n) (i : Fin n) : ℕ × Bool :=
  ((w.val i).1, decide ((w.val i).2 = true ∧ (w.val i).1 = value₄ w))

private theorem mark₄₁_bar {n : ℕ} (w : Word₄ n) (i : Fin n) :
    (mark₄₁ w i).2 = true ↔ (w.val i).2 = true ∧ (w.val i).1 = value₄ w := by
  classical
  simp [mark₄₁]

private noncomputable def to₁ {n : ℕ} (w : Word₄ n) : Word₁ n := by
  refine ⟨mark₄₁ w, w.property.bound, ?_, ?_⟩
  · intro i j hi hj
    obtain ⟨hbi, hvi⟩ := (mark₄₁_bar w i).mp hi
    obtain ⟨hbj, hvj⟩ := (mark₄₁_bar w j).mp hj
    exact w.property.bars i j hbi hbj (hvi.trans hvj.symm)
  · intro i j hi hj he
    change (w.val i).1 = (w.val j).1 at he
    cases hbi : (w.val i).2 <;> cases hbj : (w.val j).2
    · exact w.property.plain i j hbi hbj he
    · have hv : (w.val j).1 = value₄ w :=
        le_antisymm (bar_le_value₄ w j hbj) ((value₄_le_plain w ⟨j, hbj⟩ i hbi).trans he.le)
      have ht := (mark₄₁_bar w j).mpr ⟨hbj, hv⟩
      simp [hj] at ht
    · have hv : (w.val i).1 = value₄ w :=
        le_antisymm (bar_le_value₄ w i hbi) ((value₄_le_plain w ⟨i, hbi⟩ j hbj).trans he.symm.le)
      have ht := (mark₄₁_bar w i).mpr ⟨hbi, hv⟩
      simp [hi] at ht
    · exact w.property.bars i j hbi hbj he

private theorem value_to₄ {n : ℕ} (w : Word₁ n) (h : HasBar₁ w) :
    value₄ (to₄ w) = value₁ w := by
  obtain ⟨i, hi⟩ := h
  have hbi : ((to₄ w).val i).2 = true := (mark₁₄_bar w i).mpr ⟨⟨i, hi⟩, Or.inr hi⟩
  have hb : HasBar₄ (to₄ w) := ⟨i, hbi⟩
  obtain ⟨j, hj, he⟩ := value₄_witness (to₄ w) hb
  have hbj := (mark₁₄_bar w j).mp hj
  have hle : ((to₄ w).val j).1 ≤ value₁ w := by
    rcases hbj.2 with hlt | ht
    · exact hlt.le
    · exact (bar_value₁ w j ht).le
  have hge := bar_le_value₄ (to₄ w) i hbi
  change (w.val i).1 ≤ value₄ (to₄ w) at hge
  rw [bar_value₁ w i hi] at hge
  exact le_antisymm (he ▸ hle) hge

private theorem to₁_to₄ {n : ℕ} (w : Word₁ n) : to₁ (to₄ w) = w := by
  apply Subtype.ext
  funext i
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
  change (mark₄₁ (to₄ w) i).2 = true ↔ (w.val i).2 = true
  rw [mark₄₁_bar]
  change (mark₁₄ w i).2 = true ∧ (w.val i).1 = value₄ (to₄ w) ↔
    (w.val i).2 = true
  rw [mark₁₄_bar]
  by_cases h : HasBar₁ w
  · rw [value_to₄ w h]
    constructor
    · rintro ⟨⟨_, hlt | ht⟩, he⟩
      · omega
      · exact ht
    · intro hi
      exact ⟨⟨h, Or.inr hi⟩, bar_value₁ w i hi⟩
  · constructor
    · rintro ⟨⟨hb, _⟩, _⟩
      exact (h hb).elim
    · intro hi
      exact (h ⟨i, hi⟩).elim

private theorem value_to₁ {n : ℕ} (w : Word₄ n) (h : HasBar₄ w) :
    HasBar₁ (to₁ w) ∧ value₁ (to₁ w) = value₄ w := by
  obtain ⟨i, hi, he⟩ := value₄_witness w h
  have hbi : ((to₁ w).val i).2 = true := (mark₄₁_bar w i).mpr ⟨hi, he⟩
  exact ⟨⟨i, hbi⟩, (bar_value₁ (to₁ w) i hbi).symm.trans he⟩

private theorem to₄_to₁ {n : ℕ} (w : Word₄ n) : to₄ (to₁ w) = w := by
  apply Subtype.ext
  funext i
  refine Prod.ext rfl (Bool.eq_iff_iff.mpr ?_)
  change (mark₁₄ (to₁ w) i).2 = true ↔ (w.val i).2 = true
  rw [mark₁₄_bar]
  change HasBar₁ (to₁ w) ∧ ((w.val i).1 < value₁ (to₁ w) ∨
    (mark₄₁ w i).2 = true) ↔ (w.val i).2 = true
  rw [mark₄₁_bar]
  by_cases h : HasBar₄ w
  · obtain ⟨hb, hv⟩ := value_to₁ w h
    rw [hv]
    constructor
    · rintro ⟨_, hlt | ⟨hi, _⟩⟩
      · cases hi : (w.val i).2
        · have hv := value₄_le_plain w h i hi
          omega
        · rfl
      · exact hi
    · intro hi
      refine ⟨hb, ?_⟩
      rcases (bar_le_value₄ w i hi).lt_or_eq with hlt | he
      · exact Or.inl hlt
      · exact Or.inr ⟨hi, he⟩
  · have hb : ¬ HasBar₁ (to₁ w) := by
      rintro ⟨j, hj⟩
      exact h ⟨j, ((mark₄₁_bar w j).mp hj).1⟩
    constructor
    · rintro ⟨hj, _⟩
      exact (hb hj).elim
    · intro hi
      exact (h ⟨i, hi⟩).elim

private theorem wilf₁₄ : signedInvAvoidCount B₁ = signedInvAvoidCount B₄ := by
  funext n
  have hc₁ : signedInvAvoidCount B₁ n = Nat.card (Word₁ n) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => (form₁_iff e).symm)
  have hc₄ : signedInvAvoidCount B₄ n = Nat.card (Word₄ n) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => (form₄_iff e).symm)
  rw [hc₁, hc₄]
  exact Nat.card_congr ⟨to₄, to₁, to₁_to₄, to₄_to₁⟩

private abbrev B₃ : Finset SignedPattern2 :=
  {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, false⟩}

private structure Form₃ {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  plain : ∀ i, (e i).2 = false → (e i).1 = 0
  bars : ∀ i j, i ≤ j → (e i).2 = true → (e j).2 = true → (e j).1 ≤ (e i).1
  separate : ∀ i j, i < j → (e i).2 = true → (e j).2 = false → (e i).1 = 0

private theorem form₃_iff {n : ℕ} (e : Fin n → ℕ × Bool) :
    Form₃ e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ B₃, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ B₃ ↔
        ((e j).2 = false → (e j).1 ≤ (e i).1) ∧
        ((e i).2 = true → (e j).2 = false → (e i).1 ≤ (e j).1) ∧
        ((e i).2 = true → (e j).2 = true → (e j).1 ≤ (e i).1) := by
    cases (e i).2 <;> cases (e j).2 <;>
      simp [B₃, SignedPattern2.mk.injEq, compare_lt_iff_lt, compare_gt_iff_gt]; omega
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair i j).mpr ⟨fun hj => by simp [h.plain j hj],
      fun hi hj => by simp [h.separate i j hij hi hj], h.bars i j hij.le⟩
    simpa only [ho, hi, hj] using hp
  · rintro ⟨hb, ha⟩
    have hp (i j : Fin n) (hij : i < j) :=
      (pair i j).mp fun hm => ha _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
    have hz (j : Fin n) (hj : (e j).2 = false) : (e j).1 = 0 := by
      cases n with
      | zero => exact j.elim0
      | succ n =>
        have h0 : (e 0).1 = 0 := Nat.le_zero.mp (hb 0)
        by_cases he : j = 0
        · simpa [he] using h0
        · exact Nat.le_zero.mp (((hp 0 j (Fin.pos_iff_ne_zero.mpr he)).1 hj).trans h0.le)
    refine ⟨hb, hz, ?_, ?_⟩
    · intro i j hij hi hj
      rcases hij.eq_or_lt with he | hlt
      · simp [he]
      · exact (hp i j hlt).2.2 hi hj
    · intro i j hij hi hj
      exact Nat.le_zero.mp (((hp i j hij).2.1 hi hj).trans (hz j hj).le)

private abbrev Word₃ (n : ℕ) := {e : Fin n → ℕ × Bool // Form₃ e}

private instance (n : ℕ) : Finite (Word₃ n) := by
  apply Finite.of_injective (fun (w : Word₃ n) (i : Fin n) =>
    ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.bound i)⟩ : Fin (i.val + 1)),
      (w.val i).2))
  intro u v h
  apply Subtype.ext
  funext i
  exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h)

private abbrev Tail₃ (k m : ℕ) := {a : Fin m → Fin (k + 1) // Antitone a}

private def toSym₃ (k m : ℕ) (a : Tail₃ k m) : Sym (Fin (k + 1)) m :=
  ⟨(List.ofFn a.val : Multiset (Fin (k + 1))), by simp⟩

private theorem toSym₃_injective (k m : ℕ) : Function.Injective (toSym₃ k m) := by
  intro a b h
  have hp : (List.ofFn a.val).Perm (List.ofFn b.val) :=
    Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
  apply Subtype.ext
  exact List.ofFn_injective (hp.eq_of_pairwise'
    a.property.sortedGE_ofFn.pairwise b.property.sortedGE_ofFn.pairwise)

private theorem toSym₃_surjective (k m : ℕ) : Function.Surjective (toSym₃ k m) := by
  intro s
  let l := s.val.sort (fun x y => y ≤ x)
  have hl : l.length = m := by simp [l]
  let a : Fin m → Fin (k + 1) := fun i => l.get (Fin.cast hl.symm i)
  have ha : Antitone a := by
    intro i j hij
    exact (List.sortedGE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)).antitone_get
      (show Fin.cast hl.symm i ≤ Fin.cast hl.symm j from hij)
  refine ⟨⟨a, ha⟩, ?_⟩
  apply Subtype.ext
  change (List.ofFn a : Multiset (Fin (k + 1))) = s.val
  have he : List.ofFn a = l := by
    apply List.ext_getElem
    · simpa using hl.symm
    · intro i hi hj
      simp [a, List.get_eq_getElem]
  rw [he]
  exact Multiset.sort_eq _ _

private theorem tail₃_card (k m : ℕ) : Nat.card (Tail₃ k m) = (k + m).choose m := by
  rw [Nat.card_congr (Equiv.ofBijective (toSym₃ k m)
    ⟨toSym₃_injective k m, toSym₃_surjective k m⟩), Sym.natCard_sym_eq_choose, Nat.card_fin]
  congr 1
  omega

private abbrev Suffix₃ (n : ℕ) := Σ k : Fin (n + 1), Tail₃ k.val (n - k.val)

private instance (n : ℕ) : Finite (Suffix₃ n) := inferInstance

private theorem suffix₃_card (n : ℕ) : Nat.card (Suffix₃ n) = 2 ^ n := by
  rw [Nat.card_sigma]
  simp_rw [tail₃_card]
  have h (k : Fin (n + 1)) : (k.val + (n - k.val)).choose (n - k.val) = n.choose k.val := by
    have hk : k.val ≤ n := Nat.le_of_lt_succ k.isLt
    rw [Nat.add_sub_of_le hk, Nat.choose_symm hk]
  simp_rw [h]
  rw [Fin.sum_univ_eq_sum_range, Nat.sum_range_choose]

private def fill₃ {n : ℕ} (u : Suffix₃ n) (i : Fin n) : ℕ × Bool :=
  if h : i.val < u.1.val then (0, false) else
    ((u.2.val ⟨i.val - u.1.val, by have := u.1.isLt; omega⟩).val, true)

private theorem fill₃_bar {n : ℕ} (u : Suffix₃ n) (i : Fin n) :
    (fill₃ u i).2 = true ↔ u.1.val ≤ i.val := by
  unfold fill₃
  split_ifs with h <;> simp_all; omega

private def fillWord₃ {n : ℕ} (u : Suffix₃ n) : Word₃ n := by
  refine ⟨fill₃ u, ?_, ?_, ?_, ?_⟩
  · intro i
    unfold fill₃
    split_ifs with h
    · exact Nat.zero_le _
    · have hk := (u.2.val ⟨i.val - u.1.val, by have := u.1.isLt; omega⟩).isLt
      omega
  · intro i hi
    unfold fill₃ at hi ⊢
    split_ifs <;> simp_all
  · intro i j hij hi hj
    have hki := (fill₃_bar u i).mp hi
    have hkj := (fill₃_bar u j).mp hj
    have hn := u.1.isLt
    simp only [fill₃, not_lt_of_ge hki, not_lt_of_ge hkj, dite_false]
    exact u.2.property (show (⟨i.val - u.1.val, by omega⟩ : Fin (n - u.1.val)) ≤
      ⟨j.val - u.1.val, by omega⟩ from Nat.sub_le_sub_right hij u.1.val)
  · intro i j hij hi hj
    have hki := (fill₃_bar u i).mp hi
    have hkj : ¬ u.1.val ≤ j.val := by
      intro h
      have ht := (fill₃_bar u j).mpr h
      simp [hj] at ht
    have := hij
    omega

private theorem fill₃_injective (n : ℕ) : Function.Injective (@fillWord₃ n) := by
  intro u v h
  have hk : u.1 = v.1 := by
    apply Fin.ext
    rcases lt_trichotomy u.1.val v.1.val with hlt | he | hlt
    · let i : Fin n := ⟨u.1.val, by have := v.1.isLt; omega⟩
      have hu := (fill₃_bar u i).mpr le_rfl
      have hv : (fill₃ v i).2 = false := by simp [fill₃, i, hlt]
      have he := congrArg (fun w : Word₃ n => (w.val i).2) h
      change (fill₃ u i).2 = (fill₃ v i).2 at he
      simp [hu, hv] at he
    · exact he
    · let i : Fin n := ⟨v.1.val, by have := u.1.isLt; omega⟩
      have hv := (fill₃_bar v i).mpr le_rfl
      have hu : (fill₃ u i).2 = false := by simp [fill₃, i, hlt]
      have he := congrArg (fun w : Word₃ n => (w.val i).2) h
      change (fill₃ u i).2 = (fill₃ v i).2 at he
      simp [hu, hv] at he
  rcases u with ⟨k, a⟩
  rcases v with ⟨l, b⟩
  dsimp only at hk
  subst l
  congr 1
  apply Subtype.ext
  funext i
  apply Fin.ext
  let j : Fin n := ⟨k.val + i.val, by have := i.isLt; have := k.isLt; omega⟩
  have hj : ¬ j.val < k.val := by dsimp [j]; omega
  have he := congrArg (fun w : Word₃ n => (w.val j).1) h
  simpa [fillWord₃, fill₃, hj, j] using he

private def Zero₃ {n : ℕ} (w : Word₃ n) : Prop := ∀ i, (w.val i).1 = 0

private theorem positive_suffix₃ {n : ℕ} (w : Word₃ n) (h : ¬ Zero₃ w) :
    ∃ u : Suffix₃ n, fillWord₃ u = w := by
  classical
  have hb : ∃ i, (w.val i).2 = true := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    refine ⟨i, ?_⟩
    cases he : (w.val i).2
    · exact (hi (w.property.plain i he)).elim
    · rfl
  let k := WellFoundedLT.min {i : Fin n | (w.val i).2 = true} hb
  have hk : (w.val k).2 = true := wellFounded_lt.min_mem {i : Fin n | (w.val i).2 = true} hb
  have hmin (i : Fin n) (hi : (w.val i).2 = true) : k ≤ i :=
    WellFoundedLT.min_le (s := {i : Fin n | (w.val i).2 = true}) hi
  have hpos : 0 < (w.val k).1 := by
    obtain ⟨i, hi⟩ := not_forall.mp h
    have hbi : (w.val i).2 = true := by
      cases he : (w.val i).2
      · exact (hi (w.property.plain i he)).elim
      · rfl
    have hv := w.property.bars k i (hmin i hbi) hk hbi
    omega
  have hplain (i : Fin n) (hi : i < k) : (w.val i).2 = false := by
    cases he : (w.val i).2
    · rfl
    · exact (not_le_of_gt hi (hmin i he)).elim
  have hbar (i : Fin n) (hi : k ≤ i) : (w.val i).2 = true := by
    cases he : (w.val i).2
    · rcases hi.eq_or_lt with heq | hlt
      · have ht := heq ▸ hk
        simp [he] at ht
      · have hz := w.property.separate k i hlt hk he
        omega
    · rfl
  let a : Fin (n - k.val) → Fin (k.val + 1) := fun i =>
    let j : Fin n := ⟨k.val + i.val, by have := k.isLt; have := i.isLt; omega⟩
    ⟨(w.val j).1, by
      have hj : k ≤ j := by dsimp [j]; exact Nat.le_add_right _ _
      have hv := w.property.bars k j hj hk (hbar j hj)
      have hb := w.property.bound k
      omega⟩
  have ha : Antitone a := by
    intro i j hij
    apply w.property.bars
    · change k.val + i.val ≤ k.val + j.val
      exact Nat.add_le_add_left hij _
    · apply hbar
      exact Nat.le_add_right _ _
    · apply hbar
      exact Nat.le_add_right _ _
  refine ⟨⟨⟨k.val, by omega⟩, a, ha⟩, ?_⟩
  apply Subtype.ext
  funext i
  by_cases hi : i < k
  · have hp := hplain i hi
    have hin : i.val < k.val := hi
    simp only [fillWord₃, fill₃, hin, dite_true]
    exact Prod.ext (w.property.plain i hp).symm hp.symm
  · have hki : k ≤ i := le_of_not_gt hi
    have hb := hbar i hki
    have hin : ¬ i.val < k.val := hi
    simp only [fillWord₃, fill₃, hin, dite_false]
    refine Prod.ext ?_ hb.symm
    dsimp only [a]
    apply congrArg (fun j : Fin n => (w.val j).1)
    apply Fin.ext
    exact Nat.add_sub_of_le hki

private theorem zero₃_card (n : ℕ) : Nat.card {w : Word₃ n // Zero₃ w} = 2 ^ n := by
  let f : {w : Word₃ n // Zero₃ w} ≃ (Fin n → Bool) :=
    { toFun := fun w i => (w.val.val i).2
      invFun := fun b => ⟨⟨fun i => (0, b i), fun _ => Nat.zero_le _,
        fun _ _ => rfl, by simp, by simp⟩, fun _ => rfl⟩
      left_inv := fun w => by
        apply Subtype.ext
        apply Subtype.ext
        funext i
        exact Prod.ext (w.property i).symm rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

private theorem zero_suffix₃_card (n : ℕ) :
    Nat.card {u : Suffix₃ n // Zero₃ (fillWord₃ u)} = n + 1 := by
  let zeroTail (k : Fin (n + 1)) : Tail₃ k.val (n - k.val) :=
    ⟨fun _ => 0, fun _ _ _ => le_rfl⟩
  let f : {u : Suffix₃ n // Zero₃ (fillWord₃ u)} ≃ Fin (n + 1) :=
    { toFun := fun u => u.val.1
      invFun := fun k => ⟨⟨k, zeroTail k⟩, by
        intro i
        by_cases hi : i.val < k.val <;> simp [fillWord₃, fill₃, zeroTail, hi]⟩
      left_inv := fun u => by
        apply Subtype.ext
        apply fill₃_injective n
        apply Subtype.ext
        funext i
        apply Prod.ext
        · calc
            _ = 0 := by
              by_cases hi : i.val < u.val.1.val <;> simp [fillWord₃, fill₃, zeroTail, hi]
            _ = _ := (u.property i).symm
        · by_cases hi : i.val < u.val.1.val <;> simp [fillWord₃, fill₃, hi]
      right_inv := fun _ => rfl }
  rw [Nat.card_congr f, Nat.card_fin]

private theorem positive₃_card (n : ℕ) :
    Nat.card {w : Word₃ n // ¬ Zero₃ w} =
      Nat.card {u : Suffix₃ n // ¬ Zero₃ (fillWord₃ u)} := by
  let f : {u : Suffix₃ n // ¬ Zero₃ (fillWord₃ u)} → {w : Word₃ n // ¬ Zero₃ w} :=
    fun u => ⟨fillWord₃ u.val, u.property⟩
  apply (Nat.card_congr (Equiv.ofBijective f ?_)).symm
  constructor
  · intro u v h
    exact Subtype.ext (fill₃_injective n (congrArg Subtype.val h))
  · intro w
    obtain ⟨u, hu⟩ := positive_suffix₃ w.val w.property
    exact ⟨⟨u, hu ▸ w.property⟩, Subtype.ext hu⟩

private theorem count₃_formula (n : ℕ) :
    signedInvAvoidCount B₃ n + (n + 1) = 2 ^ (n + 1) := by
  classical
  have hc : signedInvAvoidCount B₃ n = Nat.card (Word₃ n) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun e => (form₃_iff e).symm)
  have hw := Nat.card_congr (Equiv.sumCompl (@Zero₃ n))
  have hs := Nat.card_congr (Equiv.sumCompl (fun u : Suffix₃ n => Zero₃ (fillWord₃ u)))
  rw [Nat.card_sum, zero₃_card, positive₃_card] at hw
  rw [Nat.card_sum, zero_suffix₃_card, suffix₃_card] at hs
  rw [hc, pow_succ]
  omega

private theorem count₂_formula (n : ℕ) :
    signedInvAvoidCount B₂ n + (n + 1) = 2 ^ (n + 1) := by
  induction n with
  | zero => simp [signedInvAvoidCount_zero]
  | succ n ih => rw [count₂_recurrence, pow_succ]; omega

private theorem wilf₂₃ : signedInvAvoidCount B₂ = signedInvAvoidCount B₃ := by
  funext n
  have h₂ := count₂_formula n
  have h₃ := count₃_formula n
  omega


/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar0\bar0, 00\}$.** For a set
$B$ of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B_1 = \{\bar1\bar0, \bar0\bar1, \bar0\bar0, 00\}$, $B_2 = \{\bar1\bar0, \bar0\bar1, \bar01, 01\}$,
$B_3 = \{\bar10, \bar0\bar1, \bar01, 01\}$, $B_4 = \{\bar10, \bar0\bar0, 0\bar1, 00\}$ and
$B_5 = \{\bar0\bar0, \bar01, 00, 1\bar0\}$. Then
$|\bar I_n(B_1)| = |\bar I_n(B_2)| = |\bar I_n(B_3)| = |\bar I_n(B_4)| = |\bar I_n(B_5)|$ for every
$n \ge 0$, and $(1 - x)^2(1 - 2x) F_{B_1}(x) = 1 - 2x + 2x^2$, that is,
$F_{B_1}(x) = (1 - 2x + 2x^2)/((1 - x)^2(1 - 2x))$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C30) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b0b0_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
          ⟨.lt, false, false⟩} ∧
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
          ⟨.lt, false, false⟩} ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.eq, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩,
          ⟨.gt, false, true⟩} ∧
    ((1 - X) ^ 2 * (1 - 2 * X)) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩,
        ⟨.eq, true, true⟩, ⟨.eq, false, false⟩} =
      1 - 2 * X + 2 * X ^ 2 := by
  refine ⟨wilf₁₂, wilf₂₃, ?_, wilf₄₅, gf₁⟩
  exact wilf₂₃.symm.trans (wilf₁₂.symm.trans wilf₁₄)

end MetaMathlibExt
