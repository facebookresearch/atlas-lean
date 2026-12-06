/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Tactic.LinearCombination
import MathlibExt.Combinatorics.Enumerative.NondecreasingParkingFunctionDyckWord
import MathlibExt.Combinatorics.Enumerative.LuckyCarsIncreasing
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Signed inversion sequences in class C39

Counting recurrences relate the two avoidance classes to Catalan numbers. The Catalan
power series gives the generating-function identity for every square root with constant term one.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C39).
-/

namespace MetaMathlibExt

open Nat PowerSeries

namespace C39

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  if b then
    {⟨.gt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}
  else
    {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, false⟩}

private def Compatible (b : Bool) (x y : ℕ × Bool) : Prop :=
  if b then
    (x.2 = true → y.2 = true → x.1 ≤ y.1) ∧
    (x.2 = false → y.1 ≤ x.1) ∧ (y.2 = false → y.1 ≤ x.1)
  else
    (x.2 = true → y.2 = true → x.1 < y.1) ∧
    (x.2 = true → y.2 = false → x.1 ≠ y.1) ∧
    (x.2 = false → y.2 = false → y.1 ≤ x.1)

private structure Valid (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  pair : ∀ i j, i < j → Compatible b (e i) (e j)

private abbrev Word (b : Bool) (n : ℕ) := {e : Fin n → ℕ × Bool // Valid b e}

private theorem valid_iff (b : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) :
    Valid b e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns b, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns b ↔
        Compatible b (e i) (e j) := by
    cases b <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp [patterns, Compatible, hi, hj, SignedPattern2.mk.injEq,
        compare_lt_iff_lt, compare_gt_iff_gt]; omega
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    intro p hp hc
    obtain ⟨i, j, hij, ho, hi, hj⟩ := (signedInvSeqContains_iff e p).mp hc
    exact (pair i j).mpr (h.pair i j hij) (by simpa only [ho, hi, hj] using hp)
  · rintro ⟨hb, ha⟩
    refine ⟨hb, fun i j hij => (pair i j).mp ?_⟩
    intro hp
    exact ha _ hp ((signedInvSeqContains_iff e _).mpr ⟨i, j, hij, rfl, rfl, rfl⟩)

private theorem count_eq (b : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns b) n = Nat.card (Word b n) := by
  rw [signedInvAvoidCount_eq_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun e => (valid_iff b e).symm)

private instance wordFinite (b : Bool) (n : ℕ) : Finite (Word b n) :=
  Finite.of_injective
    (fun (e : Word b n) (i : Fin n) =>
      ((⟨(e.val i).1, (e.property.bound i).trans_lt i.isLt⟩ : Fin n), (e.val i).2))
    (by
      intro e f h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h))

private def prependBar {n : ℕ} (w : Word false n) : Word false (n + 1) := by
  refine ⟨Fin.cons (0, true) (fun i => ((w.val i).1 + 1, (w.val i).2)), ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simpa using Nat.add_le_add_right (w.property.bound i) 1
  · intro i j hij
    induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact (lt_irrefl _ hij).elim
      | succ j => simp [Compatible]
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ hij).elim
      | succ j =>
        simpa [Compatible] using w.property.pair i j (Fin.succ_lt_succ_iff.mp hij)

private theorem firstBar_pos {n : ℕ} (w : Word false (n + 1))
    (h : (w.val 0).2 = true) (i : Fin n) : 0 < (w.val i.succ).1 := by
  have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.bound 0)
  have hp := w.property.pair 0 i.succ (Fin.succ_pos _)
  cases hi : (w.val i.succ).2 <;> simp_all [Compatible, Nat.pos_iff_ne_zero, ne_comm]

private def removeBar {n : ℕ} (w : Word false (n + 1))
    (h : (w.val 0).2 = true) : Word false n := by
  refine ⟨fun i => ((w.val i.succ).1 - 1, (w.val i.succ).2), ?_, ?_⟩
  · intro i
    have hb := w.property.bound i.succ
    have hp := firstBar_pos w h i
    simp only [Fin.val_succ] at hb
    omega
  · intro i j hij
    have hp := w.property.pair i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
    have hi := firstBar_pos w h i
    have hj := firstBar_pos w h j
    cases hs : (w.val i.succ).2 <;> cases ht : (w.val j.succ).2 <;>
      simp_all [Compatible] <;> omega

private def firstBarEquiv (n : ℕ) :
    Word false n ≃ {w : Word false (n + 1) // (w.val 0).2 = true} where
  toFun w := ⟨prependBar w, by simp [prependBar]⟩
  invFun w := removeBar w.val w.property
  left_inv w := by
    apply Subtype.ext
    funext i
    simp [prependBar, removeBar]
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    induction i using Fin.cases with
    | zero =>
      have hz : (w.val.val 0).1 = 0 := Nat.le_zero.mp (w.val.property.bound 0)
      change (0, true) = w.val.val 0
      exact Prod.ext hz.symm w.property.symm
    | succ i =>
      have hp := firstBar_pos w.val w.property i
      simp [prependBar, removeBar, Nat.sub_add_cancel hp]

private theorem firstPlain_zero {n : ℕ} (w : Word false (n + 1))
    (h : (w.val 0).2 = false) (i : Fin (n + 1)) (hi : (w.val i).2 = false) :
    (w.val i).1 = 0 := by
  have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.bound 0)
  rcases (Fin.zero_le i).eq_or_lt with he | he
  · simpa [← he] using hz
  · have hp := w.property.pair 0 i he
    simpa [Compatible, h, hi, hz] using hp

private theorem plain_zero {n : ℕ} (w : Word true n) (i : Fin n)
    (hi : (w.val i).2 = false) : (w.val i).1 = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.bound 0)
    rcases (Fin.zero_le i).eq_or_lt with he | he
    · simpa [← he] using hz
    · have hp := w.property.pair 0 i he
      simpa [Compatible, hi, hz] using hp.2.2

private abbrev Increasing (n : ℕ) :=
  {a : Fin n → ℕ // (∀ i, a i ≤ i) ∧ Monotone a}

private def increasingParkingEquiv (n : ℕ) :
    Increasing n ≃ {f : Fin n → Fin n // IsParkingFunction n f ∧ Monotone f} where
  toFun a := by
    let f (i : Fin n) : Fin n := ⟨a.val i, (a.property.1 i).trans_lt i.isLt⟩
    have hm : Monotone f := fun _ _ h => a.property.2 h
    exact ⟨f, (isParkingFunction_iff_le_id_of_monotone hm).mpr a.property.1, hm⟩
  invFun f := ⟨fun i => (f.val i).val,
    (isParkingFunction_iff_le_id_of_monotone f.property.2).mp f.property.1,
    fun _ _ h => f.property.2 h⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem increasing_card (n : ℕ) : Nat.card (Increasing n) = catalan n := by
  obtain ⟨g, -, hg⟩ := exists_dyckWord_nondecreasing_parkingFunction_bijOn n
  let e : {f : Fin n → Fin n // IsParkingFunction n f ∧ Monotone f} ≃
      {f : Fin n → Fin n // f ∈ (Finset.univ.filter
        (fun f => IsParkingFunction n f ∧ Monotone f) : Finset (Fin n → Fin n))} :=
    Equiv.subtypeEquivRight fun _ => by simp
  rw [Nat.card_congr ((increasingParkingEquiv n).trans (e.trans hg.equiv.symm))]
  change Nat.card {w : DyckWord // w.semilength = n} = catalan n
  rw [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]

private abbrev Records (n : ℕ) :=
  {a : Fin n → ℕ // (∀ i, a i ≤ i) ∧ ∀ i j, i < j → a j = 0 ∨ a i < a j}

private def pastMax {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.Iio i).sup a

private def runningMax {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  (Finset.Iic i).sup a

private theorem le_runningMax {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    a i ≤ runningMax a i := Finset.le_sup (Finset.mem_Iic.mpr le_rfl)

private theorem runningMax_mono {n : ℕ} (a : Fin n → ℕ) : Monotone (runningMax a) := by
  intro i j hij
  exact Finset.sup_mono (fun _ hk => Finset.mem_Iic.mpr
    ((Finset.mem_Iic.mp hk).trans hij))

private theorem pastMax_runningMax {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    pastMax (runningMax a) i = pastMax a i := by
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    apply Finset.sup_le
    intro k hk
    exact Finset.le_sup (Finset.mem_Iio.mpr
      ((Finset.mem_Iic.mp hk).trans_lt (Finset.mem_Iio.mp hj)))
  · apply Finset.sup_le
    intro j hj
    exact (le_runningMax a j).trans (Finset.le_sup hj)

private theorem runningMax_eq {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    runningMax a i = max (a i) (pastMax a i) := by
  have hs : Finset.Iic i = insert i (Finset.Iio i) := by
    ext j
    simp only [Finset.mem_Iic, Finset.mem_insert, Finset.mem_Iio]
    exact le_iff_eq_or_lt
  simp only [runningMax, hs, Finset.sup_insert, pastMax]

private def records {n : ℕ} (a : Fin n → ℕ) (i : Fin n) : ℕ :=
  if pastMax a i < a i then a i else 0

private theorem records_le {n : ℕ} (a : Fin n → ℕ) (i : Fin n) :
    records a i ≤ a i := by
  unfold records
  split_ifs <;> omega

private def recordsIncreasing {n : ℕ} (a : Increasing n) : Records n := by
  refine ⟨records a.val, fun i => (records_le _ i).trans (a.property.1 i), ?_⟩
  intro i j hij
  by_cases h : pastMax a.val j < a.val j
  · right
    have hj : records a.val j = a.val j := ite_eq_left h
    rw [hj]
    exact (records_le _ i).trans_lt ((Finset.le_sup (Finset.mem_Iio.mpr hij)).trans_lt h)
  · left
    exact ite_eq_right h

private def maxRecords {n : ℕ} (a : Records n) : Increasing n := by
  refine ⟨runningMax a.val, ?_, runningMax_mono _⟩
  intro i
  apply Finset.sup_le
  intro j hj
  have hj' : j ≤ i := Finset.mem_Iic.mp hj
  exact (a.property.1 j).trans hj'

private theorem records_maxRecords {n : ℕ} (a : Records n) :
    records (runningMax a.val) = a.val := by
  funext i
  rw [records, pastMax_runningMax, runningMax_eq]
  by_cases hi : a.val i = 0
  · simp [hi]
  · have hp : 0 < a.val i := Nat.pos_of_ne_zero hi
    have hf : pastMax a.val i < a.val i :=
      (Finset.sup_lt_iff hp).mpr fun j hj =>
        (a.property.2 j i (Finset.mem_Iio.mp hj)).resolve_left hi
    simp [max_eq_left hf.le, hf]

private theorem maxRecords_records {n : ℕ} (a : Increasing n) :
    runningMax (records a.val) = a.val := by
  funext i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    apply le_antisymm
    · apply Finset.sup_le
      intro j hj
      exact (records_le _ j).trans (a.property.2 (Finset.mem_Iic.mp hj))
    · by_cases hf : pastMax a.val i < a.val i
      · have hr : records a.val i = a.val i := ite_eq_left hf
        exact hr.symm.le.trans (le_runningMax _ i)
      · by_cases hi : a.val i = 0
        · simp [hi]
        · obtain ⟨j, hj, hji⟩ := (Finset.le_sup_iff (Nat.pos_of_ne_zero hi)).mp
            (le_of_not_gt hf)
          have hlt := Finset.mem_Iio.mp hj
          exact hji.trans ((ih j hlt).symm.le.trans (runningMax_mono _ hlt.le))

private def recordsEquiv (n : ℕ) : Records n ≃ Increasing n where
  toFun := maxRecords
  invFun := recordsIncreasing
  left_inv a := Subtype.ext (records_maxRecords a)
  right_inv a := Subtype.ext (maxRecords_records a)

private theorem records_card (n : ℕ) : Nat.card (Records n) = catalan n := by
  rw [Nat.card_congr (recordsEquiv n), increasing_card]

private abbrev Clean (n : ℕ) :=
  {w : Word false n // (∀ i, (w.val i).2 = false → (w.val i).1 = 0) ∧
    (∀ i, (w.val i).2 = true → 0 < (w.val i).1)}

private def cleanEquiv (n : ℕ) : Clean n ≃ Records n where
  toFun w := by
    refine ⟨fun i => (w.val.val i).1, w.val.property.bound, ?_⟩
    intro i j hij
    cases hj : (w.val.val j).2 with
    | false => exact Or.inl (w.property.1 j hj)
    | true =>
      right
      cases hi : (w.val.val i).2 with
      | false => simpa [w.property.1 i hi] using w.property.2 j hj
      | true => exact (w.val.property.pair i j hij).1 hi hj
  invFun a := by
    let e (i : Fin n) : ℕ × Bool := (a.val i, if a.val i = 0 then false else true)
    refine ⟨⟨e, a.property.1, ?_⟩, ?_, ?_⟩
    · intro i j hij
      have hp := a.property.2 i j hij
      by_cases hi : a.val i = 0 <;> by_cases hj : a.val j = 0 <;>
        simp_all [e, Compatible]
    · intro i hi
      simpa [e] using hi
    · intro i hi
      have hp : a.val i ≠ 0 := by simpa [e] using hi
      exact Nat.pos_of_ne_zero hp
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change ((w.val.val i).1, if (w.val.val i).1 = 0 then false else true) = w.val.val i
    apply Prod.ext
    · rfl
    · cases hi : (w.val.val i).2 with
      | false => simp [w.property.1 i hi]
      | true => simp [Nat.ne_of_gt (w.property.2 i hi)]
  right_inv _ := rfl

private theorem clean_card (n : ℕ) : Nat.card (Clean n) = catalan n := by
  rw [Nat.card_congr (cleanEquiv n), records_card]

private abbrev Special (n : ℕ) :=
  {w : Word false (n + 1) // (w.val 0).2 = false ∧ ∃ k, w.val k = (0, true)}

private noncomputable def zeroAt {n : ℕ} (w : Special n) : Fin (n + 1) :=
  Classical.choose w.property.2

private theorem zeroAt_eq {n : ℕ} (w : Special n) :
    w.val.val (zeroAt w) = (0, true) := Classical.choose_spec w.property.2

private theorem zeroAt_pos {n : ℕ} (w : Special n) : 0 < (zeroAt w).val := by
  by_contra! h
  have hk : zeroAt w = 0 := Fin.ext (Nat.eq_zero_of_le_zero h)
  have hb := congrArg Prod.snd (zeroAt_eq w)
  simp [hk, w.property.1] at hb

private theorem special_before {n : ℕ} (w : Special n) (i : Fin (n + 1))
    (hi : i < zeroAt w) : w.val.val i = (0, false) := by
  cases hb : (w.val.val i).2 with
  | false => exact Prod.ext (firstPlain_zero w.val w.property.1 i hb) hb
  | true =>
    have hp := (w.val.property.pair i (zeroAt w) hi).1 hb
      (by simp [zeroAt_eq w])
    simp [zeroAt_eq w] at hp

private theorem special_after {n : ℕ} (w : Special n) (i : Fin (n + 1))
    (hi : zeroAt w < i) : (w.val.val i).2 = true ∧ 0 < (w.val.val i).1 := by
  have hp := w.val.property.pair (zeroAt w) i hi
  have hz := zeroAt_eq w
  cases hb : (w.val.val i).2 with
  | false =>
    have hzero := firstPlain_zero w.val w.property.1 i hb
    have hn := hp.2.1 (by simp [hz]) hb
    simp [hz, hzero] at hn
  | true => exact ⟨rfl, by simpa [hz] using hp.1 (by simp [hz]) hb⟩

private def tailIndex {n : ℕ} (k : Fin (n + 1)) (i : Fin (n - k.val)) : Fin (n + 1) :=
  ⟨k.val + 1 + i.val, by have := i.isLt; have := k.isLt; omega⟩

private noncomputable def specialTail {n : ℕ} (w : Special n) :
    Fin (n - (zeroAt w).val) → Fin n := fun i =>
  ⟨(w.val.val (tailIndex (zeroAt w) i)).1 - 1, by
    have hp := (special_after w (tailIndex (zeroAt w) i) (by
      change (zeroAt w).val < (zeroAt w).val + 1 + i.val; omega)).2
    have hb := w.val.property.bound (tailIndex (zeroAt w) i)
    have hi := (tailIndex (zeroAt w) i).isLt
    omega⟩

private theorem specialTail_mono {n : ℕ} (w : Special n) : StrictMono (specialTail w) := by
  intro i j hij
  have hi := special_after w (tailIndex (zeroAt w) i) (by
    change (zeroAt w).val < (zeroAt w).val + 1 + i.val; omega)
  have hj := special_after w (tailIndex (zeroAt w) j) (by
    change (zeroAt w).val < (zeroAt w).val + 1 + j.val; omega)
  have ht : tailIndex (zeroAt w) i < tailIndex (zeroAt w) j := by
    change (zeroAt w).val + 1 + i.val < (zeroAt w).val + 1 + j.val
    omega
  have hp := (w.val.property.pair _ _ ht).1 hi.1 hj.1
  change (w.val.val (tailIndex (zeroAt w) i)).1 - 1 <
    (w.val.val (tailIndex (zeroAt w) j)).1 - 1
  omega

private noncomputable def specialValues {n : ℕ} (w : Special n) : Finset (Fin n) :=
  Finset.univ.image (specialTail w)

private theorem specialValues_card {n : ℕ} (w : Special n) :
    (specialValues w).card = n - (zeroAt w).val := by
  rw [specialValues, Finset.card_image_of_injective _ (specialTail_mono w).injective,
    Finset.card_univ, Fintype.card_fin]

private abbrev Proper (n : ℕ) := {s : Finset (Fin n) // s.card < n}

private noncomputable def toSubset {n : ℕ} (w : Special n) : Proper n :=
  ⟨specialValues w, by
    rw [specialValues_card]
    have hk := zeroAt_pos w
    have hn := (zeroAt w).isLt
    omega⟩

private theorem finEmbedding_bound {m n : ℕ} (f : Fin m ↪o Fin n) (i : Fin m) :
    (f i).val ≤ n - m + i.val := by
  have hs : (Finset.Ici i).image f ⊆ Finset.Ici (f i) := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_Ici.mpr (f.monotone (Finset.mem_Ici.mp hk))
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ f.injective, Fin.card_Ici, Fin.card_Ici] at hc
  have hi := i.isLt
  have hf := (f i).isLt
  omega

private def subsetWord {n : ℕ} (s : Proper n) : Fin (n + 1) → ℕ × Bool := fun i =>
  if h : i.val < n - s.val.card then (0, false)
  else if h' : i.val = n - s.val.card then (0, true)
  else ((s.val.orderEmbOfFin rfl ⟨i.val - (n - s.val.card) - 1, by
    have hs := s.property
    have hi := i.isLt
    omega⟩).val + 1, true)

private def fromSubset {n : ℕ} (s : Proper n) : Special n := by
  refine ⟨⟨subsetWord s, ?_, ?_⟩, ?_, ?_⟩
  · intro i
    unfold subsetWord
    split_ifs with hi hi'
    · simp
    · simp
    · have hb := finEmbedding_bound (s.val.orderEmbOfFin rfl)
        (⟨i.val - (n - s.val.card) - 1, by
          have := s.property; have := i.isLt; omega⟩ : Fin s.val.card)
      have hs := s.property
      dsimp only at hb
      change (s.val.orderEmbOfFin rfl _).val + 1 ≤ i.val
      omega
  · intro i j hij
    have hs := s.property
    by_cases hi : i.val < n - s.val.card
    · by_cases hj : j.val < n - s.val.card
      · simp [subsetWord, hi, hj, Compatible]
      · by_cases hj' : j.val = n - s.val.card
        · simp [subsetWord, hi, hj', Compatible]
        · simp [subsetWord, hi, hj, hj', Compatible]
    · by_cases hi' : i.val = n - s.val.card
      · have hj : ¬j.val < n - s.val.card := by change i.val < j.val at hij; omega
        have hj' : j.val ≠ n - s.val.card := by change i.val < j.val at hij; omega
        simp [subsetWord, hi', hj, hj', Compatible]
      · have hj : ¬j.val < n - s.val.card := by change i.val < j.val at hij; omega
        have hj' : j.val ≠ n - s.val.card := by change i.val < j.val at hij; omega
        have hf := (s.val.orderEmbOfFin rfl).strictMono
          (show (⟨i.val - (n - s.val.card) - 1, by
              have := i.isLt; omega⟩ : Fin s.val.card) <
            ⟨j.val - (n - s.val.card) - 1, by have := j.isLt; omega⟩ from by
              change i.val < j.val at hij
              change i.val - (n - s.val.card) - 1 < j.val - (n - s.val.card) - 1
              omega)
        simpa [subsetWord, hi, hi', hj, hj', Compatible] using Nat.add_lt_add_right hf 1
  · have hk : 0 < n - s.val.card := Nat.sub_pos_of_lt s.property
    simp [subsetWord, hk]
  · refine ⟨⟨n - s.val.card, by omega⟩, ?_⟩
    simp [subsetWord]

private theorem zeroAt_unique {n : ℕ} (w : Special n) (k : Fin (n + 1))
    (hk : w.val.val k = (0, true)) : k = zeroAt w := by
  rcases lt_trichotomy k (zeroAt w) with h | h | h
  · have hp := (w.val.property.pair k (zeroAt w) h).1
      (by simp [hk]) (by simp [zeroAt_eq w])
    simp [hk, zeroAt_eq w] at hp
  · exact h
  · have hp := (w.val.property.pair (zeroAt w) k h).1
      (by simp [zeroAt_eq w]) (by simp [hk])
    simp [hk, zeroAt_eq w] at hp

private theorem zeroAt_fromSubset {n : ℕ} (s : Proper n) :
    (zeroAt (fromSubset s)).val = n - s.val.card := by
  have hk : (⟨n - s.val.card, by omega⟩ : Fin (n + 1)) = zeroAt (fromSubset s) :=
    zeroAt_unique (fromSubset s) _ (by simp [fromSubset, subsetWord])
  exact (congrArg Fin.val hk).symm

private theorem tail_fromSubset {n : ℕ} (s : Proper n)
    (i : Fin (n - (zeroAt (fromSubset s)).val)) :
    specialTail (fromSubset s) i = s.val.orderEmbOfFin rfl
      ⟨i.val, by
        have hk := zeroAt_fromSubset s
        have hi := i.isLt
        omega⟩ := by
  have hk := zeroAt_fromSubset s
  have hi : (tailIndex (zeroAt (fromSubset s)) i).val > n - s.val.card := by
    dsimp [tailIndex]
    omega
  apply Fin.ext
  change (subsetWord s (tailIndex (zeroAt (fromSubset s)) i)).1 - 1 = _
  simp only [subsetWord, not_lt_of_ge hi.le, ↓reduceDIte, ne_of_gt hi,
    Nat.add_sub_cancel]
  congr 2
  apply Fin.ext
  dsimp [tailIndex]
  omega

private theorem values_fromSubset {n : ℕ} (s : Proper n) :
    specialValues (fromSubset s) = s.val := by
  ext v
  have hk := zeroAt_fromSubset s
  have hs := s.property
  constructor
  · intro hv
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hv
    rw [tail_fromSubset]
    exact Finset.orderEmbOfFin_mem _ _ _
  · intro hv
    let i := (s.val.orderIsoOfFin rfl).symm ⟨v, hv⟩
    let j : Fin (n - (zeroAt (fromSubset s)).val) := ⟨i.val, by have := i.isLt; omega⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_univ _, ?_⟩
    rw [tail_fromSubset]
    change (s.val.orderIsoOfFin rfl i).val = v
    exact congrArg Subtype.val ((s.val.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv⟩)

private theorem word_fromSubset {n : ℕ} (w : Special n) : fromSubset (toSubset w) = w := by
  have hc := specialValues_card w
  have hz := zeroAt_pos w
  have hn : (zeroAt w).val ≤ n := Nat.le_of_lt_succ (zeroAt w).isLt
  have hk : n - (specialValues w).card = (zeroAt w).val := by omega
  have hf : specialTail w = (specialValues w).orderEmbOfFin hc :=
    Finset.orderEmbOfFin_unique hc
      (fun i => Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩) (specialTail_mono w)
  apply Subtype.ext
  apply Subtype.ext
  funext i
  change subsetWord (toSubset w) i = w.val.val i
  by_cases hi : i.val < (zeroAt w).val
  · simpa [subsetWord, toSubset, hk, hi] using (special_before w i hi).symm
  · by_cases hi' : i.val = (zeroAt w).val
    · have he : i = zeroAt w := Fin.ext hi'
      simpa [subsetWord, toSubset, hk, hi'] using (he ▸ zeroAt_eq w).symm
    · have hgt : zeroAt w < i := by change (zeroAt w).val < i.val; omega
      let j : Fin (n - (zeroAt w).val) :=
        ⟨i.val - (zeroAt w).val - 1, by have := i.isLt; change (zeroAt w).val < i.val at hgt; omega⟩
      have hj : tailIndex (zeroAt w) j = i := by
        apply Fin.ext
        dsimp [tailIndex, j]
        change (zeroAt w).val < i.val at hgt
        omega
      have he : (specialValues w).orderEmbOfFin rfl
          (⟨i.val - (zeroAt w).val - 1, by
            have := i.isLt
            change (zeroAt w).val < i.val at hgt
            omega⟩ : Fin (specialValues w).card) =
          specialTail w j := by
        rw [hf]
        exact Finset.orderEmbOfFin_eq_orderEmbOfFin_iff.mpr rfl
      have hp := special_after w i hgt
      simp only [subsetWord, toSubset, hk, hi, ↓reduceDIte, hi']
      apply Prod.ext
      · calc
          _ = (specialTail w j).val + 1 := congrArg (fun x : Fin n => x.val + 1) he
          _ = (w.val.val i).1 := by
            change (w.val.val (tailIndex (zeroAt w) j)).1 - 1 + 1 = _
            rw [hj, Nat.sub_add_cancel hp.2]
      · exact hp.1.symm

private noncomputable def specialEquiv (n : ℕ) : Special n ≃ Proper n where
  toFun := toSubset
  invFun := fromSubset
  left_inv := word_fromSubset
  right_inv s := Subtype.ext (values_fromSubset s)

private theorem special_card (n : ℕ) : Nat.card (Special n) + 1 = 2 ^ n := by
  classical
  have hp (s : Finset (Fin n)) : s.card < n ↔ s ≠ Finset.univ := by
    have hs : s.card ≤ n := by simpa using Finset.card_le_card (Finset.subset_univ s)
    constructor
    · intro h he
      simp [he] at h
    · intro h
      by_contra! hc
      have he : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ s)
        (by simpa using hc)
      exact h he
  have he := Nat.card_congr (Equiv.sumCompl
    (fun s : Finset (Fin n) => s ≠ Finset.univ))
  have hc : Nat.card {s : Finset (Fin n) // ¬s ≠ Finset.univ} = 1 := by
    simp only [not_not]
    rw [Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun a b => Subtype.ext (a.property.trans b.property.symm)⟩,
      ⟨⟨Finset.univ, rfl⟩⟩⟩
  have ht : Nat.card {s : Finset (Fin n) // s ≠ Finset.univ} = Nat.card (Proper n) :=
    Nat.card_congr (Equiv.subtypeEquivRight fun s => (hp s).symm)
  rw [Nat.card_sum, ht, hc] at he
  have hv : Nat.card (Finset (Fin n)) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_finset, Fintype.card_fin]
  rw [hv] at he
  rw [Nat.card_congr (specialEquiv n)]
  exact he

private theorem clean_first {n : ℕ} (w : Clean (n + 1)) : (w.val.val 0).2 = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  have hp := w.property.2 0 h
  have hb := w.val.property.bound 0
  change (w.val.val 0).1 ≤ 0 at hb
  omega

private theorem clean_nozero {n : ℕ} (w : Clean n) : ¬∃ k, w.val.val k = (0, true) := by
  rintro ⟨k, hk⟩
  have hp := w.property.2 k (by simp [hk])
  simp [hk] at hp

private noncomputable def splitB (n : ℕ) :
    Word false (n + 1) ≃ Word false n ⊕ (Clean (n + 1) ⊕ Special n) := by
  classical
  let f (w : Word false (n + 1)) : Word false n ⊕ (Clean (n + 1) ⊕ Special n) :=
    if hb : (w.val 0).2 = true then Sum.inl ((firstBarEquiv n).symm ⟨w, hb⟩)
    else if hz : ∃ k, w.val k = (0, true) then
      Sum.inr (Sum.inr ⟨w, Bool.eq_false_iff.mpr hb, hz⟩)
    else Sum.inr (Sum.inl ⟨w,
      firstPlain_zero w (Bool.eq_false_iff.mpr hb),
      fun i hi => Nat.pos_of_ne_zero (fun he => hz ⟨i, Prod.ext he hi⟩)⟩)
  refine {
    toFun := f
    invFun := fun s => match s with
      | Sum.inl w => ((firstBarEquiv n) w).val
      | Sum.inr (Sum.inl w) => w.val
      | Sum.inr (Sum.inr w) => w.val
    left_inv := ?_
    right_inv := ?_ }
  · intro w
    dsimp [f]
    split_ifs with hb hz
    · exact congrArg Subtype.val ((firstBarEquiv n).apply_symm_apply ⟨w, hb⟩)
    · rfl
    · rfl
  · intro s
    rcases s with w | (w | w)
    · have hb : ((((firstBarEquiv n) w).val).val 0).2 = true :=
        ((firstBarEquiv n) w).property
      simp [f, hb]
    · have hb : ¬(w.val.val 0).2 = true := by simp [clean_first w]
      have hz := clean_nozero w
      simp only [f, hb, ↓reduceDIte, hz]
      rfl
    · have hb : ¬(w.val.val 0).2 = true := by simp [w.property.1]
      simp only [f, hb, ↓reduceDIte, w.property.2]
      rfl

private theorem recurrenceB (n : ℕ) :
    signedInvAvoidCount (patterns false) (n + 1) + 1 =
      signedInvAvoidCount (patterns false) n + catalan (n + 1) + 2 ^ n := by
  rw [count_eq, Nat.card_congr (splitB n), Nat.card_sum, Nat.card_sum, clean_card, count_eq]
  have hs := special_card n
  omega

private def appendPlain {n : ℕ} (w : Word true n) : Word true (n + 1) := by
  refine ⟨Fin.snoc w.val (0, false), ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using w.property.bound i
  · intro i j hij
    induction j using Fin.lastCases with
    | last => simp [Compatible]
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i => simpa using w.property.pair i j (Fin.castSucc_lt_castSucc_iff.mp hij)

private def dropLast {n : ℕ} (w : Word true (n + 1)) : Word true n :=
  ⟨fun i => w.val i.castSucc,
    fun i => w.property.bound i.castSucc,
    fun i j h => w.property.pair i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

private def plainLastEquiv (n : ℕ) :
    Word true n ≃ {w : Word true (n + 1) // (w.val (Fin.last n)).2 = false} where
  toFun w := ⟨appendPlain w, by simp [appendPlain]⟩
  invFun w := dropLast w.val
  left_inv w := by
    apply Subtype.ext
    funext i
    simp [appendPlain, dropLast]
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    induction i using Fin.lastCases with
    | last =>
      simp only [appendPlain, Fin.snoc_last]
      exact Prod.ext (plain_zero w.val _ w.property).symm w.property.symm
    | cast i => simp [appendPlain, dropLast]

private theorem lastPositive_bar {n : ℕ} (w : Word true (n + 1))
    (h : 0 < (w.val (Fin.last n)).1) (i : Fin (n + 1)) : (w.val i).2 = true := by
  cases hi : (w.val i).2 with
  | false =>
    have hz := plain_zero w i hi
    rcases (Fin.le_last i).eq_or_lt with he | he
    · exact ((Nat.ne_of_gt h) (by simpa [he] using hz)).elim
    · have hp := (w.property.pair i (Fin.last n) he).2.1 hi
      omega
  | true => rfl

private abbrev Positive (n : ℕ) :=
  {a : Increasing (n + 1) // 0 < a.val (Fin.last n)}

private def positiveLastEquiv (n : ℕ) :
    {w : Word true (n + 1) // 0 < (w.val (Fin.last n)).1} ≃ Positive n where
  toFun w := by
    refine ⟨⟨fun i => (w.val.val i).1, w.val.property.bound, ?_⟩, w.property⟩
    intro i j hij
    rcases hij.eq_or_lt with he | he
    · simp [he]
    · exact (w.val.property.pair i j he).1
        (lastPositive_bar w.val w.property i) (lastPositive_bar w.val w.property j)
  invFun a := by
    refine ⟨⟨fun i => (a.val.val i, true), a.val.property.1, ?_⟩, a.property⟩
    intro i j hij
    simpa [Compatible] using a.val.property.2 hij.le
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change ((w.val.val i).1, true) = w.val.val i
    exact Prod.ext rfl (lastPositive_bar w.val w.property i).symm
  right_inv _ := rfl

private theorem zeroLast_zero {n : ℕ} (w : Word true (n + 1))
    (h : w.val (Fin.last n) = (0, true)) (i : Fin (n + 1)) : (w.val i).1 = 0 := by
  cases hi : (w.val i).2 with
  | false => exact plain_zero w i hi
  | true =>
    rcases (Fin.le_last i).eq_or_lt with he | he
    · simp [he, h]
    · have hp := (w.property.pair i (Fin.last n) he).1 hi (by simp [h])
      simpa [h] using hp

private def zeroLastEquiv (n : ℕ) :
    (Fin n → Bool) ≃ {w : Word true (n + 1) // w.val (Fin.last n) = (0, true)} where
  toFun f := by
    let e : Fin (n + 1) → ℕ × Bool := Fin.snoc (fun i => (0, f i)) (0, true)
    refine ⟨⟨e, ?_, ?_⟩, ?_⟩
    · intro i
      induction i using Fin.lastCases <;> simp [e]
    · intro i j _
      have hz (i : Fin (n + 1)) : (e i).1 = 0 := by
        induction i using Fin.lastCases <;> simp [e]
      simp [Compatible, hz]
    · simp [e]
  invFun w i := (w.val.val i.castSucc).2
  left_inv f := by
    funext i
    simp
  right_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change Fin.snoc (α := fun _ => ℕ × Bool)
      (fun j => (0, (w.val.val j.castSucc).2)) (0, true) i = w.val.val i
    induction i using Fin.lastCases with
    | last => simpa only [Fin.snoc_last] using w.property.symm
    | cast i =>
      simp only [Fin.snoc_castSucc]
      exact Prod.ext (zeroLast_zero w.val w.property _).symm rfl

private instance increasingFinite (n : ℕ) : Finite (Increasing n) :=
  Finite.of_equiv {f : Fin n → Fin n // IsParkingFunction n f ∧ Monotone f}
    (increasingParkingEquiv n).symm

private theorem positive_card (n : ℕ) : Nat.card (Positive n) + 1 = catalan (n + 1) := by
  classical
  have hc : Nat.card {a : Increasing (n + 1) // ¬0 < a.val (Fin.last n)} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => ?_⟩,
      ⟨⟨⟨fun _ => 0, fun _ => Nat.zero_le _, monotone_const⟩, by simp⟩⟩⟩
    apply Subtype.ext
    apply Subtype.ext
    funext i
    have hle := a.val.property.2 (Fin.le_last i)
    have hz := a.property
    have hle' := b.val.property.2 (Fin.le_last i)
    have hz' := b.property
    omega
  have he := Nat.card_congr (Equiv.sumCompl
    (fun a : Increasing (n + 1) => 0 < a.val (Fin.last n)))
  simpa only [Nat.card_sum, hc, increasing_card] using he

private noncomputable def splitC (n : ℕ) :
    Word true (n + 1) ≃ Word true n ⊕ ((Fin n → Bool) ⊕ Positive n) := by
  classical
  let f (w : Word true (n + 1)) : Word true n ⊕ ((Fin n → Bool) ⊕ Positive n) :=
    if hp : (w.val (Fin.last n)).2 = false then
      Sum.inl ((plainLastEquiv n).symm ⟨w, hp⟩)
    else if hz : (w.val (Fin.last n)).1 = 0 then
      Sum.inr (Sum.inl ((zeroLastEquiv n).symm
        ⟨w, Prod.ext hz (Bool.eq_true_of_ne_false hp)⟩))
    else Sum.inr (Sum.inr ((positiveLastEquiv n) ⟨w, Nat.pos_of_ne_zero hz⟩))
  refine {
    toFun := f
    invFun := fun s => match s with
      | Sum.inl w => ((plainLastEquiv n) w).val
      | Sum.inr (Sum.inl w) => ((zeroLastEquiv n) w).val
      | Sum.inr (Sum.inr w) => ((positiveLastEquiv n).symm w).val
    left_inv := ?_
    right_inv := ?_ }
  · intro w
    dsimp [f]
    split_ifs with hp hz
    · exact congrArg Subtype.val ((plainLastEquiv n).apply_symm_apply ⟨w, hp⟩)
    · exact congrArg Subtype.val ((zeroLastEquiv n).apply_symm_apply
        ⟨w, Prod.ext hz (Bool.eq_true_of_ne_false hp)⟩)
    · exact congrArg Subtype.val ((positiveLastEquiv n).symm_apply_apply
        ⟨w, Nat.pos_of_ne_zero hz⟩)
  · intro s
    rcases s with w | (w | w)
    · simp [f, appendPlain, plainLastEquiv, dropLast]
    · simp [f, zeroLastEquiv]
    · have hp : 0 < (((positiveLastEquiv n).symm w).val.val (Fin.last n)).1 :=
        ((positiveLastEquiv n).symm w).property
      have hb := lastPositive_bar ((positiveLastEquiv n).symm w).val hp (Fin.last n)
      simp only [f, hb, Bool.true_eq_false, ↓reduceDIte, Nat.ne_of_gt hp]
      simp

private theorem recurrenceC (n : ℕ) :
    signedInvAvoidCount (patterns true) (n + 1) + 1 =
      signedInvAvoidCount (patterns true) n + catalan (n + 1) + 2 ^ n := by
  rw [count_eq, Nat.card_congr (splitC n), Nat.card_sum, Nat.card_sum, count_eq]
  have hb : Nat.card (Fin n → Bool) = 2 ^ n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [hb]
  have hp := positive_card n
  omega

private abbrev K : ℚ⟦X⟧ := map (Nat.castRingHom ℚ) catalanSeries

private theorem catalan_eq : K ^ 2 * X + 1 = K := by
  simpa only [map_pow, map_add, map_mul, map_X, map_one] using
    congrArg (map (Nat.castRingHom ℚ)) catalanSeries_sq_mul_X_add_one

private theorem sqrt_eq (S : ℚ⟦X⟧) (h0 : constantCoeff S = 1)
    (hS : S ^ 2 = 1 - 4 * X) : S = 1 - 2 * X * K := by
  have ht : (1 - 2 * X * K) ^ 2 = (1 - 4 * X : ℚ⟦X⟧) := by
    linear_combination 4 * X * catalan_eq
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hS.trans ht.symm) with h | h
  · exact h
  · have hc := congrArg constantCoeff h
    norm_num [h0] at hc

private theorem gf_of_recurrence (B : Finset SignedPattern2)
    (h : ∀ n, signedInvAvoidCount B (n + 1) + 1 =
      signedInvAvoidCount B n + catalan (n + 1) + 2 ^ n)
    (S : ℚ⟦X⟧) (h0 : constantCoeff S = 1) (hS : S ^ 2 = 1 - 4 * X) :
    2 * X * (1 - X) ^ 2 * (1 - 2 * X) * signedInvAvoidGF B =
      1 - 3 * X + 2 * X ^ 2 + 2 * X ^ 3 - (1 - 3 * X + 2 * X ^ 2) * S := by
  let H : ℚ⟦X⟧ := mk 1
  let G : ℚ⟦X⟧ := rescale 2 H
  have hh : H * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ
  have hg : G * (1 - 2 * X) = 1 := by
    simpa [G, rescale_X, map_ofNat] using congrArg (rescale (2 : ℚ)) hh
  have hf : (1 - X) * signedInvAvoidGF B = K + X * (G - H) := by
    ext n
    cases n with
    | zero =>
      simp only [sub_mul, one_mul, map_sub, coeff_zero_X_mul, sub_zero, map_add,
        coeff_map, catalanSeries_coeff, coeff_signedInvAvoidGF, catalan_zero,
        signedInvAvoidCount_zero, map_one, Nat.cast_one, add_zero]
    | succ n =>
      have hn : (signedInvAvoidCount B (n + 1) : ℚ) + 1 =
          signedInvAvoidCount B n + catalan (n + 1) + (2 : ℚ) ^ n := by
        exact_mod_cast h n
      simp only [sub_mul, one_mul, map_sub, coeff_succ_X_mul, coeff_signedInvAvoidGF,
        map_add, coeff_map, catalanSeries_coeff, G,
        coeff_rescale, H, coeff_mk, Pi.one_apply, mul_one]
      change (signedInvAvoidCount B (n + 1) : ℚ) - signedInvAvoidCount B n =
        (catalan (n + 1) : ℚ) + ((2 : ℚ) ^ n - 1)
      linarith
  have hf' : (1 - X) ^ 2 * (1 - 2 * X) * signedInvAvoidGF B =
      (1 - X) * (1 - 2 * X) * K + X ^ 2 := by
    linear_combination (1 - X) * (1 - 2 * X) * hf + X * (1 - X) * hg -
      X * (1 - 2 * X) * hh
  rw [sqrt_eq S h0 hS]
  linear_combination 2 * X * hf'

end C39

open C39 in
/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar0, \bar00, 01\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar0, \bar00, 01\}$ and $C = \{\bar1\bar0, \bar01, 0\bar1, 01\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and for every power series
$S \in \mathbb{Q}[[x]]$ with constant term $1$ and $S^2 = 1 - 4x$,
$$
2x(1 - x)^2(1 - 2x) F_B(x) = 1 - 3x + 2x^2 + 2x^3 - (1 - 3x + 2x^2) S.
$$
This is the formula
$F_B(x) = \bigl(1 - 3x + 2x^2 + 2x^3 - (1 - 3x + 2x^2)\sqrt{1 - 4x}\bigr)/(2x(1 - x)^2(1 - 2x))$
multiplied by its denominator, with $S = \sqrt{1 - 4x}$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C39) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b0_b00_01 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩,
          ⟨.lt, false, false⟩} ∧
    ∀ S : ℚ⟦X⟧, constantCoeff S = 1 → S ^ 2 = 1 - 4 * X →
      2 * X * (1 - X) ^ 2 * (1 - 2 * X) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.eq, true, true⟩,
          ⟨.eq, true, false⟩, ⟨.lt, false, false⟩} =
        1 - 3 * X + 2 * X ^ 2 + 2 * X ^ 3 - (1 - 3 * X + 2 * X ^ 2) * S := by
  have hw : signedInvAvoidCount (patterns false) = signedInvAvoidCount (patterns true) := by
    funext n
    induction n with
    | zero => simp [signedInvAvoidCount_zero]
    | succ n ih =>
      have hb := recurrenceB n
      have hc := recurrenceC n
      omega
  constructor
  · exact hw
  · intro S h0 hS
    exact gf_of_recurrence (patterns false) recurrenceB S h0 hS

end MetaMathlibExt
