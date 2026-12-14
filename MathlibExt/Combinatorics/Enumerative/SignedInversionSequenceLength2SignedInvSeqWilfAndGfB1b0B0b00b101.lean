/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.Logic.Equiv.Sum


/-!
# Signed inversion sequences in class C25

The two avoidance classes are related by toggling every bar. Splitting the first class
according to its last magnitude gives its counting recurrence and generating-function identity.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C25).
-/

namespace MetaMathlibExt

namespace C25

private abbrev Entry := ℕ × Bool

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  if b then
    {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}
  else
    {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, false⟩}

private structure Valid {n : ℕ} (b : Bool) (e : Fin n → Entry) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  increasing : ∀ i j, i < j → (e i).2 = b → (e j).2 = b → (e i).1 < (e j).1
  decreasing : ∀ i j, i < j → (e i).2 ≠ b → (e j).1 ≤ (e i).1

private theorem prefix_value {n : ℕ} (e : Fin n → Entry) (b : Bool)
    (bound : ∀ i, (e i).1 ≤ i)
    (distinct : ∀ i j, i < j → (e i).2 = b → (e j).2 = b → (e i).1 ≠ (e j).1) :
    ∀ i, (∀ j ≤ i, (e j).2 = b) → (e i).1 = i := by
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro h
    apply le_antisymm (bound i)
    by_contra! hlt
    let j : Fin n := ⟨(e i).1, hlt.trans i.isLt⟩
    have hj : j < i := hlt
    have hv := ih j hj (fun k hk => h k (hk.trans hj.le))
    exact distinct j i hj (h j hj.le) (h i le_rfl) hv

private theorem strict_of_weak {n : ℕ} (e : Fin n → Entry) (b : Bool)
    (bound : ∀ i, (e i).1 ≤ i)
    (distinct : ∀ i j, i < j → (e i).2 = b → (e j).2 = b → (e i).1 ≠ (e j).1)
    (equal : ∀ i j, i < j → (e i).2 ≠ b → (e j).2 = b → (e j).1 = (e i).1) :
    ∀ i j, i < j → (e i).2 = b → (e j).2 = b → (e i).1 < (e j).1 := by
  intro i j hij hi hj
  have before (k : Fin n) (hk : k ≤ i) : (e k).2 = b := by
    by_contra hb
    rcases hk.lt_or_eq with hki | rfl
    · exact distinct i j hij hi hj
        ((equal k i hki hb hi).trans (equal k j (hki.trans hij) hb hj).symm)
    · exact hb hi
  have hv := prefix_value e b bound distinct i before
  by_contra! hle
  have hkval : (e j).1 ≤ i.val := hle.trans hv.le
  let k : Fin n := ⟨(e j).1, hkval.trans_lt i.isLt⟩
  have hk : k ≤ i := hkval
  have hvk := prefix_value e b bound distinct k (fun l hl => before l (hl.trans hk))
  exact distinct k j (hk.trans_lt hij) (before k hk) hj hvk

private theorem equal_of_valid {n : ℕ} {b : Bool} {e : Fin n → Entry} (h : Valid b e)
    (i j : Fin n) (hij : i < j) (hi : (e i).2 ≠ b) (hj : (e j).2 = b) :
    (e j).1 = (e i).1 := by
  apply le_antisymm (h.decreasing i j hij hi)
  by_contra! hlt
  have hkval : (e j).1 < i.val := hlt.trans_le (h.bound i)
  let k : Fin n := ⟨(e j).1, hkval.trans i.isLt⟩
  have hki : k < i := hkval
  by_cases hk : (e k).2 = b
  · have before (l : Fin n) (hl : l ≤ k) : (e l).2 = b := by
      rcases hl.lt_or_eq with hlk | rfl
      · by_contra hb
        have hd := (h.decreasing l j (hlk.trans (hki.trans hij)) hb).trans (h.bound l)
        have hlv : l.val < (e j).1 := hlk
        omega
      · exact hk
    have hv := prefix_value e b h.bound
      (fun l m hlm hl hm => (h.increasing l m hlm hl hm).ne) k before
    have hs := h.increasing k j (hki.trans hij) hk hj
    change (e k).1 < k.val at hs
    omega
  · have hd := (h.decreasing k i hki hk).trans (h.bound k)
    change (e i).1 ≤ (e j).1 at hd
    omega

private def Compatible (b : Bool) (x y : Entry) : Prop :=
  if b then
    (x.2 = true → y.2 = true → x.1 < y.1) ∧ (x.2 = false → y.1 ≤ x.1)
  else
    (x.2 = false → y.2 = false → x.1 ≠ y.1) ∧
      (x.2 = true → y.2 = false → y.1 = x.1) ∧
      (x.2 = true → y.2 = true → y.1 ≤ x.1)

private theorem avoids_iff {n : ℕ} (e : Fin n → Entry) (b : Bool) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔
      ∀ i j, i < j → Compatible b (e i) (e j) := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns b ↔
        Compatible b (e i) (e j) := by
    cases b <;> cases hi : (e i).2 <;> cases hj : (e j).2 <;>
      simp [patterns, Compatible, hi, hj, SignedPattern2.mk.injEq, compare_lt_iff_lt,
        compare_gt_iff_gt]; omega
  constructor
  · intro h i j hij
    exact (pair i j).mp fun hp => h _ hp ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair i j).mpr (h i j hij)
    simpa only [ho, hi, hj] using hp

private theorem valid_iff {n : ℕ} (e : Fin n → Entry) (b : Bool) :
    Valid b e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns b, ¬ SignedInvSeqContains e p := by
  rw [avoids_iff]
  cases b
  · constructor
    · intro h
      refine ⟨h.bound, fun i j hij => ?_⟩
      change (_ → _ → _) ∧ (_ → _ → _) ∧ (_ → _ → _)
      refine ⟨fun hi hj => (h.increasing i j hij hi hj).ne, ?_, ?_⟩
      · intro hi hj
        exact equal_of_valid h i j hij (by simpa using hi) hj
      · intro hi _
        exact h.decreasing i j hij (by simpa using hi)
    · rintro ⟨bound, pairs⟩
      have hp i j hij := pairs i j hij
      simp only [Compatible, Bool.false_eq_true, ↓reduceIte] at hp
      refine ⟨bound, strict_of_weak e false bound (fun i j hij => (hp i j hij).1)
        (fun i j hij hi hj => (hp i j hij).2.1 (by simpa using hi) hj), ?_⟩
      intro i j hij hi
      have hi' : (e i).2 = true := by simpa using hi
      cases hj : (e j).2
      · exact ((hp i j hij).2.1 hi' hj).le
      · exact (hp i j hij).2.2 hi' hj
  · constructor
    · intro h
      refine ⟨h.bound, fun i j hij => ?_⟩
      exact ⟨h.increasing i j hij, fun hi => h.decreasing i j hij (by simpa using hi)⟩
    · rintro ⟨bound, pairs⟩
      exact ⟨bound, fun i j hij => (pairs i j hij).1,
        fun i j hij hi => (pairs i j hij).2 (by simpa using hi)⟩

private abbrev Word (b : Bool) (n : ℕ) := {e : Fin n → Entry // Valid b e}

private theorem count_eq (b : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns b) n = Nat.card (Word b n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => (valid_iff e b).symm)

private def flipWord {n : ℕ} {b : Bool} (w : Word b n) : Word (!b) n :=
  ⟨fun i => ((w.val i).1, !(w.val i).2), w.property.bound,
    fun i j hij hi hj => w.property.increasing i j hij (by simpa using hi) (by simpa using hj),
    fun i j hij hi => w.property.decreasing i j hij (by simpa using hi)⟩

private def flipEquiv (n : ℕ) : Word true n ≃ Word false n where
  toFun := flipWord
  invFun := flipWord
  left_inv w := by
    apply Subtype.ext
    funext i
    simp [flipWord]
  right_inv w := by
    apply Subtype.ext
    funext i
    simp [flipWord]

private instance wordFinite (b : Bool) (n : ℕ) : Finite (Word b n) :=
  Finite.of_injective
    (fun (w : Word b n) (i : Fin n) =>
      ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.bound i)⟩ : Fin (i.val + 1)), (w.val i).2))
    (by
      intro u v h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h))

private abbrev last {n : ℕ} (w : Word true (n + 1)) := w.val (Fin.last n)

private def appendPlain {n : ℕ} (w : Word true n) : Word true (n + 1) := by
  refine ⟨Fin.snoc w.val (0, false), ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simp
    | cast i => simpa using w.property.bound i
  · intro i j hij hi hj
    induction j using Fin.lastCases with
    | last => simp at hj
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i =>
        simpa using w.property.increasing i j (Fin.castSucc_lt_castSucc_iff.mp hij)
          (by simpa using hi) (by simpa using hj)
  · intro i j hij hi
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i =>
        simpa using w.property.decreasing i j (Fin.castSucc_lt_castSucc_iff.mp hij)
          (by simpa using hi)

private def dropLast {n : ℕ} (w : Word true (n + 1)) : Word true n :=
  ⟨Fin.init w.val, fun i => w.property.bound i.castSucc,
    fun i j hij => w.property.increasing i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hij),
    fun i j hij => w.property.decreasing i.castSucc j.castSucc
      (Fin.castSucc_lt_castSucc_iff.mpr hij)⟩

private theorem drop_append {n : ℕ} (w : Word true n) : dropLast (appendPlain w) = w := by
  apply Subtype.ext
  exact Fin.init_snoc (α := fun _ => Entry) (0, false) w.val

private theorem append_drop {n : ℕ} (w : Word true (n + 1)) (h : last w = (0, false)) :
    appendPlain (dropLast w) = w := by
  apply Subtype.ext
  change Fin.snoc (Fin.init w.val) (0, false) = w.val
  rw [← h, Fin.snoc_init_self]

private def raiseWord {n : ℕ} (w : Word true n) : Word true (n + 1) := by
  refine ⟨Fin.cons (0, true) (fun i => ((w.val i).1 + 1, (w.val i).2)), ?_, ?_, ?_⟩
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i => simpa using Nat.add_le_add_right (w.property.bound i) 1
  · intro i
    induction i using Fin.cases with
    | zero =>
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j => simp
    | succ i =>
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        intro hij hi hj
        simpa using Nat.add_lt_add_right
          (w.property.increasing i j (Fin.succ_lt_succ_iff.mp hij) hi hj) 1
  · intro i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      intro j
      induction j using Fin.cases with
      | zero => simp
      | succ j =>
        intro hij hi
        simpa using Nat.add_le_add_right
          (w.property.decreasing i j (Fin.succ_lt_succ_iff.mp hij) hi) 1

private theorem positive_head {n : ℕ} (w : Word true (n + 1)) (h : 0 < (last w).1) :
    w.val 0 = (0, true) := by
  have hz : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.bound 0)
  refine Prod.ext hz ?_
  by_contra hb
  rcases (Fin.zero_le (Fin.last n)).eq_or_lt with heq | hlt
  · have hv : (last w).1 = 0 := by simpa only [heq] using hz
    omega
  · have hd := w.property.decreasing 0 (Fin.last n) hlt hb
    change (last w).1 ≤ (w.val 0).1 at hd
    omega

private theorem positive_tail {n : ℕ} (w : Word true (n + 1)) (h : 0 < (last w).1)
    (i : Fin n) : 0 < (w.val i.succ).1 := by
  by_cases hi : (w.val i.succ).2 = true
  · have hh := positive_head w h
    have hs := w.property.increasing 0 i.succ (by simp)
      (congrArg Prod.snd hh) hi
    have hz := congrArg Prod.fst hh
    omega
  · rcases (Fin.le_last i.succ).lt_or_eq with hlt | heq
    · exact h.trans_le (w.property.decreasing i.succ (Fin.last n) hlt hi)
    · simpa only [heq] using h

private def lowerPositive {n : ℕ} (w : Word true (n + 1)) (h : 0 < (last w).1) :
    Word true n := by
  refine ⟨fun i => ((w.val i.succ).1 - 1, (w.val i.succ).2), ?_, ?_, ?_⟩
  · intro i
    exact Nat.sub_le_of_le_add (w.property.bound i.succ)
  · intro i j hij hi hj
    have hs := w.property.increasing i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi hj
    have hp := positive_tail w h i
    dsimp
    omega
  · intro i j hij hi
    exact Nat.sub_le_sub_right
      (w.property.decreasing i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi) 1

private theorem raise_lower {n : ℕ} (w : Word true (n + 1)) (h : 0 < (last w).1) :
    raiseWord (lowerPositive w h) = w := by
  apply Subtype.ext
  funext i
  induction i using Fin.cases with
  | zero => exact (positive_head w h).symm
  | succ i =>
    change ((w.val i.succ).1 - 1 + 1, (w.val i.succ).2) = w.val i.succ
    exact Prod.ext (Nat.sub_add_cancel (positive_tail w h i)) rfl

private theorem raise_positive {n : ℕ} (w : Word true (n + 1)) :
    0 < (last (raiseWord w)).1 := by
  change 0 < (Fin.cons (α := fun _ => Entry) (0, true) (fun i => ((w.val i).1 + 1, (w.val i).2))
    (Fin.last n).succ).1
  simp

private theorem lower_raise {n : ℕ} (w : Word true (n + 1)) :
    lowerPositive (raiseWord w) (raise_positive w) = w := by
  apply Subtype.ext
  funext i
  simp [lowerPositive, raiseWord]

private def barredZero (n : ℕ) : Word true (n + 1) := by
  refine ⟨fun i => (0, decide (i = Fin.last n)), fun _ => Nat.zero_le _, ?_, fun _ _ _ _ => le_rfl⟩
  intro i j hij hi _
  have heq : i = Fin.last n := of_decide_eq_true hi
  subst i
  exact (not_lt_of_ge (Fin.le_last _) hij).elim

private theorem zero_bar_eq {n : ℕ} (w : Word true (n + 1))
    (hz : (last w).1 = 0) (hb : (last w).2 = true) : w = barredZero n := by
  have plain (i : Fin (n + 1)) (hi : i < Fin.last n) : (w.val i).2 = false := by
    cases hs : (w.val i).2
    · rfl
    · have hl := w.property.increasing i (Fin.last n) hi hs hb
      change (w.val i).1 < (last w).1 at hl
      omega
  apply Subtype.ext
  funext i
  by_cases hi : i = Fin.last n
  · simpa [barredZero, hi, last] using (Prod.ext hz hb : last w = (0, true))
  · have hilast : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
    have hs := plain i hilast
    have hv : (w.val i).1 = 0 := by
      have h0 : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.bound 0)
      rcases (Fin.zero_le i).eq_or_lt with heq | hlt
      · simpa only [← heq] using h0
      · have hd := w.property.decreasing 0 i hlt
          (by simpa using plain 0 (hlt.trans hilast))
        omega
    simpa [barredZero, hi] using (Prod.ext hv hs : w.val i = (0, false))

private theorem card_zero (n : ℕ) :
    Nat.card {w : Word true (n + 1) // (last w).1 = 0} = Nat.card (Word true n) + 1 := by
  classical
  let Zero := {w : Word true (n + 1) // (last w).1 = 0}
  let plain (w : Zero) := (last w.val).2 = false
  let plainEquiv : {w // plain w} ≃ Word true n :=
    { toFun := fun w => dropLast w.val.val
      invFun := fun w => ⟨⟨appendPlain w, by simp [last, appendPlain]⟩,
        by simp [plain, last, appendPlain]⟩
      left_inv := fun w => Subtype.ext (Subtype.ext (append_drop _
        (Prod.ext w.val.property w.property)))
      right_inv := drop_append }
  have card_bar : Nat.card {w : Zero // ¬ plain w} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun u v => Subtype.ext (Subtype.ext ?_)⟩, ?_⟩
    · exact (zero_bar_eq u.val.val u.val.property (by simpa [plain] using u.property)).trans
        (zero_bar_eq v.val.val v.val.property (by simpa [plain] using v.property)).symm
    · exact ⟨⟨⟨barredZero n, by simp [last, barredZero]⟩, by simp [plain, last, barredZero]⟩⟩
  rw [← Nat.card_congr (Equiv.sumCompl plain), Nat.card_sum, Nat.card_congr plainEquiv, card_bar]

private theorem recurrence (n : ℕ) :
    signedInvAvoidCount (patterns true) (n + 2) =
      2 * signedInvAvoidCount (patterns true) (n + 1) + 1 := by
  classical
  let positive (w : Word true (n + 2)) := 0 < (last w).1
  let posEquiv : {w // positive w} ≃ Word true (n + 1) :=
    { toFun := fun w => lowerPositive w.val w.property
      invFun := fun w => ⟨raiseWord w, raise_positive w⟩
      left_inv := fun w => Subtype.ext (raise_lower w.val w.property)
      right_inv := lower_raise }
  let zeroEquiv : {w // ¬ positive w} ≃
      {w : Word true (n + 2) // (last w).1 = 0} :=
    Equiv.subtypeEquivRight fun w => by simp [positive, Nat.eq_zero_of_not_pos]
  simp only [count_eq]
  rw [← Nat.card_congr (Equiv.sumCompl positive), Nat.card_sum,
    Nat.card_congr posEquiv, Nat.card_congr zeroEquiv, card_zero]
  omega

end C25

open Nat PowerSeries

@[expose] public section

open C25 in
/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar0, 0\bar1, 01\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar0, 0\bar1, 01\}$ and $C = \{\bar10, \bar0\bar1, \bar01, 00\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and $(1 - x)(1 - 2x) F_B(x) = 1 - x + x^2$,
that is, $F_B(x) = (1 - x + x^2)/((1 - x)(1 - 2x))$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C25) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b0_0b1_01 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.eq, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
          ⟨.eq, false, false⟩} ∧
    ((1 - X) * (1 - 2 * X)) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.eq, true, true⟩,
        ⟨.lt, false, true⟩, ⟨.lt, false, false⟩} =
      1 - X + X ^ 2
    := by
  constructor
  · funext n
    exact (count_eq true n).trans
      ((Nat.card_congr (flipEquiv n)).trans (count_eq false n).symm)
  · let F := signedInvAvoidGF (patterns true)
    change ((1 - X) * (1 - 2 * X)) * F = 1 - X + X ^ 2
    have expand : ((1 - X) * (1 - 2 * X)) * F =
        F - (X * F + X * F + X * F) + (X * (X * F) + X * (X * F)) := by
      ring
    have numerator : (1 - X + X ^ 2 : ℚ⟦X⟧) = 1 - X + X * (X * 1) := by ring
    have a2 : signedInvAvoidCount (patterns true) 2 = 5 := by
      have h := recurrence 0
      norm_num only [signedInvAvoidCount_one] at h
      exact h
    rw [expand, numerator]
    ext n
    rcases n with _ | _ | _ | n
    · norm_num only [map_add, map_sub, coeff_zero_X_mul, F, coeff_signedInvAvoidGF,
        signedInvAvoidCount_zero, coeff_one, coeff_X, ite_true, ite_false]
    · norm_num [coeff_succ_X_mul, coeff_zero_X_mul, F, coeff_signedInvAvoidGF,
        signedInvAvoidCount_one, signedInvAvoidCount_zero]
    · norm_num [coeff_succ_X_mul, coeff_zero_X_mul, F, coeff_signedInvAvoidGF,
        signedInvAvoidCount_one, signedInvAvoidCount_zero, coeff_one, coeff_X, a2]
    · simp only [map_add, map_sub, coeff_succ_X_mul, F, coeff_signedInvAvoidGF,
        coeff_one, coeff_X, Nat.succ_ne_zero, Nat.succ.injEq, ite_false, sub_zero]
      have hnat :
          signedInvAvoidCount (patterns true) (n + 3) +
              2 * signedInvAvoidCount (patterns true) (n + 1) =
            3 * signedInvAvoidCount (patterns true) (n + 2) := by
        have h1 := recurrence n
        have h2 : signedInvAvoidCount (patterns true) (n + 3) =
            2 * signedInvAvoidCount (patterns true) (n + 2) + 1 := by
          simpa only [Nat.add_assoc] using recurrence (n + 1)
        omega
      have h :
          (signedInvAvoidCount (patterns true) (n + 3) : ℚ) +
              2 * signedInvAvoidCount (patterns true) (n + 1) =
            3 * signedInvAvoidCount (patterns true) (n + 2) := by
        exact_mod_cast hnat
      linarith


end

end MetaMathlibExt
