/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Signed inversion sequences in class C41

The two pattern sets have the same avoidance counts. Counting the first class by barred
letters and the second by unbarred letters gives the same recurrence and finite geometric
sums. These sums give the coefficient identity for the generating function.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C41).
-/

namespace MetaMathlibExt

open Nat PowerSeries

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  if b then {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}
  else {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩}
private def Compatible (b : Bool) (x y : ℕ × Bool) : Prop :=
  (x.2 = !b → y.2 = !b → x.1 ≠ y.1) ∧
  (x.2 = b → y.2 = b → if b then x.1 < y.1 else y.1 ≤ x.1) ∧
  (x.2 = !b → y.2 = b → if b then y.1 ≤ x.1 else x.1 < y.1)
private theorem avoids_iff (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → Compatible b (e i) (e j) := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns b ↔
        Compatible b (e i) (e j) := by
    cases b <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp [patterns, Compatible, hi, hj, SignedPattern2.mk.injEq, compare_lt_iff_lt,
        compare_gt_iff_gt] <;> omega
  constructor
  · intro h i j hij
    exact (pair i j).mp fun hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hm ⟨i, j, hij, ho, hs, ht⟩
    apply (pair i j).mpr (h i j hij)
    simpa only [ho, hs, ht] using hm
private structure Valid (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  pairs : ∀ i j, i < j → Compatible b (e i) (e j)
private abbrev Word (b : Bool) (n : ℕ) := {e : Fin n → ℕ × Bool // Valid b e}
private instance wordFinite (b : Bool) (n : ℕ) : Finite (Word b n) :=
  Finite.of_injective
    (fun (w : Word b n) (i : Fin n) =>
      ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.bound i)⟩ : Fin (i.val + 1)), (w.val i).2))
    (by
      intro u v h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h))
private def marks (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) : ℕ :=
  (Finset.univ.filter fun i => (e i).2 = b).card
private abbrev Marked (b : Bool) (n j : ℕ) := {w : Word b n // marks b w.val = j}
private def canonical (b : Bool) (n a : ℕ) (i : Fin n) : ℕ × Bool :=
  if b then (i.val, decide (i.val < a))
  else (min i.val a, decide (i.val < a))
private theorem eligible_unique (b : Bool) {n : ℕ} (w : Word b n) (a : ℕ)
    (h : ∀ i, Compatible b (w.val i) (a, b)) : w.val = canonical b n a := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hb := w.property.bound i
    have hc := h i
    cases b
    · simp only [Compatible, Bool.not_false, Bool.false_eq_true, ↓reduceIte, true_implies] at hc
      by_cases hi : i.val < a
      · have hs : (w.val i).2 = true := by
          cases hs : (w.val i).2
          · have := hc.2.1 hs; omega
          · rfl
        have hv : (w.val i).1 = i.val := by
          by_contra hv
          have hlt : (w.val i).1 < i.val := by omega
          let k : Fin n := ⟨(w.val i).1, hlt.trans i.isLt⟩
          have hk : k < i := hlt
          have hp := ih k hk
          have hk' : k.val < a := hlt.trans hi
          have he : w.val k = (k.val, true) := by
            simpa [canonical, hk', Nat.min_eq_left (Nat.le_of_lt hk')] using hp
          have hc' := w.property.pairs k i hk
          have hv := congrArg Prod.fst he
          exact hc'.1 (congrArg Prod.snd he) hs hv
        simp only [canonical, Bool.false_eq_true, ↓reduceIte, decide_eq_true hi,
          Nat.min_eq_left (Nat.le_of_lt hi)]
        exact Prod.ext hv hs
      · have hs : (w.val i).2 = false := by
          cases hs : (w.val i).2
          · rfl
          · have hlt : (w.val i).1 < a := hc.2.2 hs
            let k : Fin n := ⟨(w.val i).1, by omega⟩
            have hk : k < i := by change (w.val i).1 < i.val; omega
            have hp := ih k hk
            have hk' : k.val < a := hlt
            have he : w.val k = (k.val, true) := by
              simpa [canonical, hk', Nat.min_eq_left (Nat.le_of_lt hk')] using hp
            have hc' := w.property.pairs k i hk
            have hv := congrArg Prod.fst he
            exact (hc'.1 (congrArg Prod.snd he) hs hv).elim
        have hv : (w.val i).1 = a := by
          have hlo := hc.2.1 hs
          rcases eq_or_lt_of_le (Nat.le_of_not_gt hi) with hia | hia
          · omega
          · let k : Fin n := ⟨a, hia.trans i.isLt⟩
            have hk : k < i := hia
            have he : w.val k = (a, false) := by
              simpa [canonical, k] using ih k hk
            have hc' := w.property.pairs k i hk
            simp [Compatible, he, hs] at hc'
            have : k.val = a := rfl
            omega
        simp only [canonical, Bool.false_eq_true, ↓reduceIte, decide_eq_false hi,
          Nat.min_eq_right (Nat.le_of_not_gt hi)]
        exact Prod.ext hv hs
    · simp only [Compatible, Bool.not_true, Bool.true_eq_false, ↓reduceIte, true_implies] at hc
      by_cases hi : i.val < a
      · have hs : (w.val i).2 = true := by
          cases hs : (w.val i).2
          · have := hc.2.2 hs; omega
          · rfl
        have hv : (w.val i).1 = i.val := by
          by_contra hv
          have hlt : (w.val i).1 < i.val := by omega
          let k : Fin n := ⟨(w.val i).1, hlt.trans i.isLt⟩
          have hk : k < i := hlt
          have hk' : k.val < a := hlt.trans hi
          have he : w.val k = (k.val, true) := by simpa [canonical, hk'] using ih k hk
          have hc' := w.property.pairs k i hk
          simp [Compatible, he, hs] at hc'
          have : k.val = (w.val i).1 := rfl
          omega
        simp only [canonical, ↓reduceIte, decide_eq_true hi]
        exact Prod.ext hv hs
      · have hs : (w.val i).2 = false := by
          cases hs : (w.val i).2
          · rfl
          · have hlt : (w.val i).1 < a := hc.2.1 hs
            let k : Fin n := ⟨(w.val i).1, by omega⟩
            have hk : k < i := by change (w.val i).1 < i.val; omega
            have hk' : k.val < a := hlt
            have he : w.val k = (k.val, true) := by simpa [canonical, hk'] using ih k hk
            have hc' := w.property.pairs k i hk
            simp [Compatible, he, hs] at hc'
            have : k.val = (w.val i).1 := rfl
            omega
        have hv : (w.val i).1 = i.val := by
          have hlo := hc.2.2 hs
          by_contra hv
          have hlt : (w.val i).1 < i.val := by omega
          let k : Fin n := ⟨(w.val i).1, hlt.trans i.isLt⟩
          have hk : k < i := hlt
          have hk' : ¬ k.val < a := by change ¬ (w.val i).1 < a; omega
          have he : w.val k = (k.val, false) := by simpa [canonical, hk'] using ih k hk
          have hc' := w.property.pairs k i hk
          have hv := congrArg Prod.fst he
          exact (hc'.1 (congrArg Prod.snd he) hs hv).elim
        simp only [canonical, ↓reduceIte, decide_eq_false hi]
        exact Prod.ext hv hs
private theorem marks_le (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) : marks b e ≤ n := by
  simpa [marks] using Finset.card_filter_le (s := (Finset.univ : Finset (Fin n)))
    (p := fun i => (e i).2 = b)
private theorem marks_snoc (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) (x : ℕ × Bool) :
    marks b (Fin.snoc e x) = marks b e + if x.2 = b then 1 else 0 := by
  classical
  simp only [marks, Finset.card_filter]
  rw [Fin.sum_univ_castSucc]
  simp
private theorem marks_canonical (b : Bool) (n a : ℕ) (ha : a ≤ n) :
    marks b (canonical b n a) = if b then a else n - a := by
  cases b
  · have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => i.val < a)
    simp only [Fin.card_filter_val_lt, Nat.min_eq_right ha, Finset.card_fin] at hsplit
    have he : marks false (canonical false n a) =
        (Finset.univ.filter fun i : Fin n => ¬i.val < a).card := by
      simp [marks, canonical]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [he]
    omega
  · simpa [marks, canonical, Nat.min_eq_right ha] using
      (Fin.card_filter_val_lt (n := n) (m := a))
private def initWord (b : Bool) {n : ℕ} (w : Word b (n + 1)) : Word b n :=
  ⟨Fin.init w.val, fun i => w.property.bound i.castSucc,
    fun i j hij => w.property.pairs i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩
private def extendWord (b : Bool) {n : ℕ} (w : Word b n) (x : ℕ × Bool)
    (hx : x.1 ≤ n) (hc : ∀ i, Compatible b (w.val i) x) : Word b (n + 1) := by
  refine ⟨Fin.snoc w.val x, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using hx
    | cast i => simpa using w.property.bound i
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa using hc i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i => simpa using w.property.pairs i j (Fin.castSucc_lt_castSucc_iff.mp hij)
private def canonicalExtension (b : Bool) (n a : ℕ) (ha : a ≤ n) : Word b (n + 1) := by
  have hc : ∀ i : Fin n, Compatible b (canonical b n a i) (a, b) := by
    intro i
    cases b <;> by_cases hi : i.val < a <;> simp [Compatible, canonical, hi] <;> omega
  have hp : ∀ i j : Fin n, i < j → Compatible b (canonical b n a i) (canonical b n a j) := by
    intro i j hij
    have hij' : i.val < j.val := hij
    cases b <;> by_cases hi : i.val < a <;> by_cases hj : j.val < a <;>
      simp [Compatible, canonical, hi, hj] <;> omega
  have hb : ∀ i : Fin n, (canonical b n a i).1 ≤ i := by
    intro i
    cases b <;> simp [canonical]
  exact extendWord b ⟨canonical b n a, hb, hp⟩ (a, b) ha hc
private abbrev LastMarked (b : Bool) (n j : ℕ) (s : Bool) :=
  {w : Marked b (n + 1) j // (w.val.val (Fin.last n)).2 = s}
private theorem card_special (b : Bool) (n j : ℕ) (hj : j ≤ n) :
    Nat.card (LastMarked b n (j + 1) b) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  have shape (w : LastMarked b n (j + 1) b) :
      w.val.val = canonicalExtension b n (if b then j else n - j) (by
        cases b with
        | false => simp
        | true => exact hj) := by
    let a := (w.val.val.val (Fin.last n)).1
    have ha : a ≤ n := w.val.val.property.bound (Fin.last n)
    have hlast : w.val.val.val (Fin.last n) = (a, b) := Prod.ext rfl w.property
    have he := eligible_unique b (initWord b w.val.val) a (by
      intro i
      change Compatible b (w.val.val.val i.castSucc) (a, b)
      simpa only [hlast] using
        w.val.val.property.pairs i.castSucc (Fin.last n) (Fin.castSucc_lt_last i))
    change Fin.init w.val.val.val = canonical b n a at he
    have hm := marks_snoc b (Fin.init w.val.val.val) (a, b)
    rw [← hlast, Fin.snoc_init_self, w.val.property] at hm
    simp only [w.property, ite_true] at hm
    have hmark := marks_canonical b n a ha
    have haval : a = if b then j else n - j := by
      rw [he] at hm
      rw [hmark] at hm
      cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
        omega
    apply Subtype.ext
    change w.val.val.val = Fin.snoc (canonical b n (if b then j else n - j))
      ((if b then j else n - j), b)
    rw [← haval, ← he, ← hlast, Fin.snoc_init_self]
  constructor
  · exact ⟨fun u v => Subtype.ext (Subtype.ext ((shape u).trans (shape v).symm))⟩
  · let a := if b then j else n - j
    have ha : a ≤ n := by
      cases b with
      | false => simp [a]
      | true => simpa [a] using hj
    refine ⟨⟨⟨canonicalExtension b n a ha, ?_⟩, ?_⟩⟩
    · change marks b (Fin.snoc (canonical b n a) (a, b)) = j + 1
      rw [marks_snoc, marks_canonical b n a ha]
      cases b <;> simp [a, Nat.sub_sub_self hj]
    · simp [canonicalExtension, extendWord]
private def ordinaryChoices (b : Bool) {n : ℕ} (w : Word b n) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun a => ∀ i, (w.val i).2 = !b → (w.val i).1 ≠ a.val
private theorem card_choices (b : Bool) {n : ℕ} (w : Word b n) :
    (ordinaryChoices b w).card = marks b w.val + 1 := by
  classical
  let s := Finset.univ.filter fun i : Fin n => (w.val i).2 = !b
  let f (i : Fin n) : Fin (n + 1) := ⟨(w.val i).1, by have := w.property.bound i; omega⟩
  have hinj : Set.InjOn f s := by
    intro i hi k hk he
    have hi' : (w.val i).2 = !b := (Finset.mem_filter.mp hi).2
    have hk' : (w.val k).2 = !b := (Finset.mem_filter.mp hk).2
    have he' : (w.val i).1 = (w.val k).1 := congrArg Fin.val he
    rcases lt_trichotomy i k with hik | hik | hik
    · exact ((w.property.pairs i k hik).1 hi' hk' he').elim
    · exact hik
    · exact ((w.property.pairs k i hik).1 hk' hi' he'.symm).elim
  have hcard := Finset.card_image_of_injOn hinj
  have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin n))) (fun i => (w.val i).2 = b)
  have hs : s.card + marks b w.val = n := by
    have he : s = Finset.univ.filter fun i : Fin n => ¬(w.val i).2 = b := by
      ext i
      cases b <;> cases (w.val i).2 <;> simp [s]
    rw [he]
    change _ + marks b w.val = n
    simp only [marks, Finset.card_fin] at hsplit ⊢
    omega
  have he : ordinaryChoices b w = Finset.univ \ s.image f := by
    ext a
    simp only [ordinaryChoices, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_image, not_exists, not_and]
    constructor
    · intro h i hi hia
      exact h i (Finset.mem_filter.mp hi).2 (congrArg Fin.val hia)
    · intro h i hi he
      exact h i (by simp [s, hi]) (Fin.ext he)
  rw [he, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin, hcard]
  omega
private theorem init_marks (b : Bool) {n j : ℕ} (w : Marked b (n + 1) j) :
    marks b (initWord b w.val).val +
      (if (w.val.val (Fin.last n)).2 = b then 1 else 0) = j := by
  have h := marks_snoc b (Fin.init w.val.val) (w.val.val (Fin.last n))
  rw [Fin.snoc_init_self, w.property] at h
  exact h.symm
private def ordinaryEquiv (b : Bool) (n j : ℕ) :
    (w : Marked b n j) × {a : Fin (n + 1) // a ∈ ordinaryChoices b w.val} ≃
      LastMarked b n j (!b) where
  toFun w := by
    have hc : ∀ i, Compatible b (w.1.val.val i) (w.2.val.val, !b) := by
      intro i
      have h := (Finset.mem_filter.mp w.2.property).2 i
      have hb : (!b) ≠ b := by cases b <;> decide
      exact ⟨fun hi _ => h hi, fun _ hi => (hb hi).elim, fun _ hi => (hb hi).elim⟩
    refine ⟨⟨extendWord b w.1.val (w.2.val.val, !b) (Nat.le_of_lt_succ w.2.val.isLt) hc, ?_⟩, ?_⟩
    · change marks b (Fin.snoc w.1.val.val (w.2.val.val, !b)) = j
      rw [marks_snoc, w.1.property]
      cases b <;> simp
    · simp [extendWord]
  invFun w := by
    have hm : marks b (initWord b w.val.val).val = j := by
      have h := init_marks b w.val
      rw [w.property] at h
      cases b <;> simpa using h
    refine ⟨⟨initWord b w.val.val, hm⟩, ⟨⟨(w.val.val.val (Fin.last n)).1,
      Nat.lt_succ_of_le (w.val.val.property.bound (Fin.last n))⟩, ?_⟩⟩
    simp only [ordinaryChoices, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i hi
    have h := w.val.val.property.pairs i.castSucc (Fin.last n) (Fin.castSucc_lt_last i)
    exact h.1 hi w.property
  left_inv w := by
    apply Sigma.ext
    · apply Subtype.ext
      apply Subtype.ext
      change Fin.init (α := fun _ => ℕ × Bool)
        (Fin.snoc w.1.val.val (w.2.val.val, !b)) = w.1.val.val
      exact Fin.init_snoc (α := fun _ => ℕ × Bool) _ _
    · apply (Subtype.heq_iff_coe_eq (fun a => by
        simp only [initWord, extendWord, Fin.init_snoc (α := fun _ => ℕ × Bool)])).mpr
      apply Fin.ext
      simp [extendWord]
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    apply Subtype.ext
    change Fin.snoc (Fin.init w.val.val.val)
      ((w.val.val.val (Fin.last n)).1, !b) = w.val.val.val
    have he : ((w.val.val.val (Fin.last n)).1, !b) = w.val.val.val (Fin.last n) :=
      Prod.ext rfl w.property.symm
    rw [he]
    exact Fin.snoc_init_self _
private theorem card_ordinary (b : Bool) (n j : ℕ) :
    Nat.card (LastMarked b n j (!b)) = (j + 1) * Nat.card (Marked b n j) := by
  classical
  let := Fintype.ofFinite (Marked b n j)
  rw [← Nat.card_congr (ordinaryEquiv b n j), Nat.card_sigma]
  have h (w : Marked b n j) :
      Nat.card {a : Fin (n + 1) // a ∈ ordinaryChoices b w.val} = j + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, card_choices, w.property]
  simp only [h, Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.card_eq_fintype_card]
  exact Nat.mul_comm _ _
private theorem card_by_last (b : Bool) (n j : ℕ) :
    Nat.card (Marked b (n + 1) j) = Nat.card (LastMarked b n j b) +
      Nat.card (LastMarked b n j (!b)) := by
  classical
  have he : {w : Marked b (n + 1) j // ¬ (w.val.val (Fin.last n)).2 = b} ≃
      LastMarked b n j (!b) :=
    Equiv.subtypeEquivRight fun w => by cases b <;> cases (w.val.val (Fin.last n)).2 <;> simp
  rw [← Nat.card_congr (Equiv.sumCompl (fun w : Marked b (n + 1) j =>
    (w.val.val (Fin.last n)).2 = b)), Nat.card_sum, Nat.card_congr he]
private theorem card_marked_succ (b : Bool) (n j : ℕ) (hj : j ≤ n) :
    Nat.card (Marked b (n + 1) (j + 1)) =
      (j + 2) * Nat.card (Marked b n (j + 1)) + 1 := by
  rw [card_by_last, card_special b n j hj, card_ordinary]
  simp only [show j + 1 + 1 = j + 2 from by omega]
  exact Nat.add_comm _ _
private theorem card_marked_too_large (b : Bool) (n j : ℕ) (hj : n < j) :
    Nat.card (Marked b n j) = 0 := by
  have : IsEmpty (Marked b n j) := ⟨fun w => by
    have h := marks_le b w.val.val
    rw [w.property] at h
    omega⟩
  simp
private theorem card_marked_zero (b : Bool) (n : ℕ) : Nat.card (Marked b n 0) = 1 := by
  induction n with
  | zero =>
    rw [Nat.card_eq_one_iff_unique]
    constructor
    · exact ⟨fun u v => Subtype.ext (Subtype.ext (funext fun i => i.elim0))⟩
    · exact ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, by simp [marks]⟩⟩
  | succ n ih =>
    have : IsEmpty (LastMarked b n 0 b) := ⟨fun w => by
      have h := init_marks b w.val
      rw [w.property] at h
      simp at h⟩
    rw [card_by_last, card_ordinary, ih]
    simp
private theorem card_marked (b : Bool) (n j : ℕ) (hj : 1 ≤ j) (hjn : j ≤ n) :
    Nat.card (Marked b n j) = ∑ k ∈ Finset.range (n - j + 1), (j + 1) ^ k := by
  induction n with
  | zero => omega
  | succ n ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [card_marked_succ b n k (by omega)]
    by_cases hkn : k + 1 ≤ n
    · rw [ih hkn]
      have he : n + 1 - (k + 1) + 1 = (n - (k + 1) + 1) + 1 := by omega
      rw [he]
      conv_rhs =>
        rw [Finset.sum_range_succ']
        simp only [pow_succ, pow_zero, Finset.sum_mul]
      rw [show k.succ + 1 = k + 2 from by omega, Nat.mul_comm, Finset.sum_mul]
    · rw [card_marked_too_large b n (k + 1) (by omega)]
      have he : n - k + 1 = 1 := by omega
      simp [he]
private theorem count_eq_card (b : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns b) n = Nat.card (Word b n) := by
  rw [signedInvAvoidCount_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => by
    constructor
    · intro h
      exact ⟨h.1, (avoids_iff b e).mp h.2⟩
    · intro h
      exact ⟨h.bound, (avoids_iff b e).mpr h.pairs⟩)
private theorem card_word (b : Bool) (n : ℕ) :
    Nat.card (Word b n) = ∑ j ∈ Finset.range (n + 1), Nat.card (Marked b n j) := by
  classical
  let f (w : Word b n) : Fin (n + 1) := ⟨marks b w.val, Nat.lt_succ_of_le (marks_le b w.val)⟩
  let e (j : Fin (n + 1)) : {w : Word b n // f w = j} ≃ Marked b n j.val :=
    Equiv.subtypeEquivRight fun w => by simp [f, Fin.ext_iff]
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp only [Nat.card_congr (e _)]
  exact Fin.sum_univ_eq_sum_range (fun j => Nat.card (Marked b n j)) (n + 1)
private theorem count_formula (b : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns b) n =
      1 + ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (n - j + 1), (j + 1) ^ k := by
  rw [count_eq_card, card_word]
  have he : Finset.range (n + 1) = Finset.Icc 0 n := by
    ext j
    simp
  have hs : Finset.Icc 0 n = insert 0 (Finset.Icc 1 n) := by
    ext j
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [he, hs, Finset.sum_insert (by simp), card_marked_zero]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  exact card_marked b n j (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2
private theorem coeff_geometric (a : ℚ) (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ : ℚ⟦X⟧) = a ^ n := by
  have he : PowerSeries.rescale a (PowerSeries.mk 1 : ℚ⟦X⟧) =
      (1 - PowerSeries.C a * PowerSeries.X)⁻¹ := by
    apply (PowerSeries.eq_inv_iff_mul_eq_one (by simp)).mpr
    simpa using congrArg (PowerSeries.rescale a) (PowerSeries.mk_one_mul_one_sub_eq_one ℚ)
  rw [← he, PowerSeries.coeff_rescale, PowerSeries.coeff_mk]
  simp
private theorem coeff_one_inverse (n : ℕ) :
    PowerSeries.coeff n ((1 - PowerSeries.X)⁻¹ : ℚ⟦X⟧) = 1 := by
  simpa using coeff_geometric 1 n
private theorem coeff_product (a : ℕ) (n : ℕ) :
    PowerSeries.coeff n (((1 - PowerSeries.X)⁻¹ : ℚ⟦X⟧) *
      (1 - (a : ℚ⟦X⟧) * PowerSeries.X)⁻¹) =
        ∑ k ∈ Finset.range (n + 1), (a : ℚ) ^ k := by
  rw [mul_comm, PowerSeries.coeff_mul]
  simp only [show (a : ℚ⟦X⟧) = PowerSeries.C (a : ℚ) by simp, coeff_geometric,
    coeff_one_inverse, mul_one]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ _
private theorem coeff_target (n : ℕ) :
    PowerSeries.coeff n (((1 - PowerSeries.X)⁻¹ : ℚ⟦X⟧) + (1 - PowerSeries.X)⁻¹ *
      ∑ j ∈ Finset.Icc 1 n, PowerSeries.X ^ j *
        (1 - ((j + 1 : ℕ) : ℚ⟦X⟧) * PowerSeries.X)⁻¹) =
      ((1 + ∑ j ∈ Finset.Icc 1 n, ∑ k ∈ Finset.range (n - j + 1), (j + 1) ^ k : ℕ) : ℚ) := by
  rw [map_add, coeff_one_inverse, Finset.mul_sum, map_sum]
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_sum, Nat.cast_pow]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := (Finset.mem_Icc.mp hj).2
  rw [← mul_assoc, mul_comm ((1 - PowerSeries.X)⁻¹ : ℚ⟦X⟧), mul_assoc,
    PowerSeries.coeff_X_pow_mul']
  simp only [hjn, ↓reduceIte]
  simpa only [Nat.cast_add, Nat.cast_one] using coeff_product (j + 1) (n - j)

@[expose] public section

/-- **Mansour–Safadi Theorem 3, class C41 (signed patterns 1̄0̄, 0̄0̄, 01̄, 00).** A signed
inversion sequence of length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1,
\dots, k - 1, \overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$,
$01$, $10$, each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as
$|\tau_1|$, $|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write
$\bar I_n(B)$ for the set of signed inversion sequences of length $n$ that avoid every pattern in
$B$, and $F_B(x) = \sum_{n \ge 0} |\bar I_n(B)|\,x^n$ in $\mathbb{Q}[[x]]$. Let
$B_1 = \{\bar 1\bar 0, \bar 0\bar 0, 0\bar 1, 00\}$ and
$B_2 = \{\bar 1 0, \bar 0\bar 0, \bar 0 0, 01\}$.
For every $n \ge 0$, $|\bar I_n(B_1)| = |\bar I_n(B_2)|$, and the coefficient of $x^n$ in
$F_{B_1}(x)$ equals the coefficient of $x^n$ in
$(1 - x)^{-1} + (1 - x)^{-1} \sum_{j=1}^{n} x^j (1 - (j + 1)x)^{-1}$.

Since the terms with $j > n$ contribute nothing to $x^n$, this says
$F_{B_1}(x) = \frac{1}{1 - x}\bigl(1 + \sum_{j \ge 1} x^j / (1 - (j + 1)x)\bigr)$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C41) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩,
          ⟨.lt, false, false⟩} ∧
    ∀ n, coeff n (signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩}) =
      coeff n ((1 - X)⁻¹ + (1 - X)⁻¹ * ∑ j ∈ Finset.Icc 1 n, X ^ j * (1 - ((j + 1 : ℕ) : ℚ⟦X⟧) *
            X)⁻¹) := by
  constructor
  · funext n
    exact (count_formula true n).trans (count_formula false n).symm
  · intro n
    rw [coeff_signedInvAvoidGF]
    exact (congrArg (fun m : ℕ => (m : ℚ)) (count_formula true n)).trans (coeff_target n).symm
end

end MetaMathlibExt
