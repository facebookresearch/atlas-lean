/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.RingTheory.PowerSeries.WellKnown
import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2ClassC38

/-!
# Signed inversion sequences in class C16

This module proves the Wilf-equivalence and generating-function identity for class C16.
Flipping the bar flags gives the Wilf-equivalence. Splitting a nonempty avoider by its first
bar flag relates its count to class C38 and to words of zeros with at most one switch of bar flag.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C16).
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

namespace signedInvSeq_wilf_and_gf_b0b1_b00_0b1_01

private abbrev patterns (s : Bool) : Finset SignedPattern2 :=
  {⟨if s then .eq else .gt, true, !s⟩, ⟨.lt, true, true⟩,
    ⟨.lt, false, true⟩, ⟨.lt, false, false⟩}

private structure Form (s : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  barred : ∀ i, (e i).2 = true → (e i).1 = 0
  fall : ∀ i j, i < j → (e i).2 = false → (e j).1 ≤ (e i).1
  separate : s = true → ∀ i j, i < j → (e i).2 = true → (e j).2 = false →
    (e j).1 ≠ 0

private theorem form_iff (s : Bool) {n : ℕ} (e : Fin n → ℕ × Bool) :
    Form s e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns s, ¬ SignedInvSeqContains e p := by
  have pair (i j : Fin n) :
      ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∉ patterns s ↔
      (((e i).2 = false ∨ (e j).2 = true) → (e j).1 ≤ (e i).1) ∧
      (s = true → (e i).2 = true → (e j).2 = false → (e i).1 ≠ (e j).1) ∧
      (s = false → (e i).2 = true → (e j).2 = true → (e i).1 ≤ (e j).1) := by
    cases s <;> cases (e i).2 <;> cases (e j).2 <;>
      simp [patterns, SignedPattern2.mk.injEq, compare_lt_iff_lt,
        compare_gt_iff_gt, and_comm]; omega
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro p hp ⟨i, j, hij, ho, hi, hj⟩
    apply (pair i j).mpr ?_ (by simpa only [ho, hi, hj] using hp)
    refine ⟨?_, ?_, ?_⟩
    · rintro (hi | hj)
      · exact h.fall i j hij hi
      · simp [h.barred j hj]
    · intro hs hi hj he
      exact h.separate hs i j hij hi hj (he ▸ h.barred i hi)
    · intro _ hi hj
      simp [h.barred i hi, h.barred j hj]
  · rintro ⟨hb, ha⟩
    have hp (i j : Fin n) (hij : i < j) :=
      (pair i j).mp fun hm => ha _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
    have hz (j : Fin n) (hj : (e j).2 = true) : (e j).1 = 0 := by
      cases n with
      | zero => exact j.elim0
      | succ n =>
        have h0 : (e 0).1 = 0 := Nat.le_zero.mp (hb 0)
        by_cases he : j = 0
        · simpa [he] using h0
        · have hlt : (0 : Fin (n + 1)) < j := Fin.pos_iff_ne_zero.mpr he
          exact Nat.le_zero.mp (((hp 0 j hlt).1 (Or.inr hj)).trans h0.le)
    refine ⟨hb, hz, fun i j hij hi => (hp i j hij).1 (Or.inl hi), ?_⟩
    intro hs i j hij hi hj he
    exact (hp i j hij).2.1 hs hi hj (by rw [hz i hi, he])

private abbrev Word (s : Bool) (n : ℕ) := {e : Fin n → ℕ × Bool // Form s e}

private theorem count_form (s : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns s) n = Nat.card (Word s n) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun e => (form_iff s e).symm)

private instance (s : Bool) (n : ℕ) : Finite (Word s n) := by
  let f (w : Word s n) : Fin n → Fin (n + 1) × Bool :=
    fun i => (⟨(w.val i).1, by have := w.property.bound i; omega⟩, (w.val i).2)
  apply Finite.of_injective f
  intro v w h
  apply Subtype.ext
  funext i
  have hi := congrFun h i
  exact Prod.ext (congrArg (fun x => x.1.val) hi) (congrArg (fun x => x.2) hi)

private def liftEntry (x : ℕ × Bool) : ℕ × Bool :=
  (if x.2 then 0 else x.1 + 1, x.2)

private def lowerEntry (x : ℕ × Bool) : ℕ × Bool := (x.1 - 1, x.2)

private def liftWord {n : ℕ} (w : Word false n) : Word true (n + 1) := by
  refine ⟨Fin.cons (0, true) (fun i => liftEntry (w.val i)), ?_⟩
  constructor
  · intro i
    refine Fin.cases (by simp) (fun i => ?_) i
    cases hi : (w.val i).2 <;> simp [liftEntry, hi, w.property.bound i]
  · intro i
    refine Fin.cases (by simp) (fun i => ?_) i
    simp [liftEntry]
  · intro i j hij hi
    revert hij hi
    refine Fin.cases (by simp) (fun i => ?_) i
    refine Fin.cases (by simp) (fun j => ?_) j
    simp only [Fin.cons_succ, liftEntry, Fin.succ_lt_succ_iff]
    intro hij hi
    have h := w.property.fall i j hij hi
    cases hj : (w.val j).2 <;> simp [hi]; omega
  · intro _ i j hij _ hj
    revert hij hj
    refine Fin.cases (by simp) (fun i => ?_) j
    simp [liftEntry]

private theorem positive {n : ℕ} (w : Word true (n + 1))
    (h : (w.val 0).2 = true) (i : Fin (n + 1)) (hi : (w.val i).2 = false) :
    0 < (w.val i).1 := by
  by_cases hz : i = 0
  · subst i
    simp [h] at hi
  · exact Nat.pos_of_ne_zero
      (w.property.separate rfl 0 i (Fin.pos_iff_ne_zero.mpr hz) h hi)

private def lowerWord {n : ℕ} (w : Word true (n + 1)) : Word false n := by
  refine ⟨fun i => lowerEntry (w.val i.succ), ?_⟩
  constructor
  · intro i
    have hb := w.property.bound i.succ
    change (w.val i.succ).1 - 1 ≤ i.val
    change (w.val i.succ).1 ≤ i.val + 1 at hb
    omega
  · intro i hi
    simp only [lowerEntry] at hi ⊢
    rw [w.property.barred i.succ hi]
  · intro i j hij hi
    exact Nat.sub_le_sub_right
      (w.property.fall i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij) hi) 1
  · simp

private theorem lower_lift {n : ℕ} (w : Word false n) :
    lowerWord (liftWord w) = w := by
  apply Subtype.ext
  funext i
  apply Prod.ext
  · cases hi : (w.val i).2
    · simp [lowerWord, lowerEntry, liftWord, liftEntry, hi]
    · simp [lowerWord, lowerEntry, liftWord, liftEntry, hi, w.property.barred i hi]
  · rfl

private theorem lift_lower {n : ℕ} (w : Word true (n + 1))
    (h : (w.val 0).2 = true) : liftWord (lowerWord w) = w := by
  apply Subtype.ext
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · exact Prod.ext (w.property.barred 0 h).symm h.symm
  · apply Prod.ext
    · cases hi : (w.val i.succ).2
      · simp [liftWord, liftEntry, lowerWord, lowerEntry, hi,
          Nat.sub_add_cancel (positive w h i.succ hi)]
      · simp [liftWord, liftEntry, lowerWord, lowerEntry, hi, w.property.barred i.succ hi]
    · rfl

private def barredEquiv (n : ℕ) : {w : Word true (n + 1) // (w.val 0).2 = true} ≃
    Word false n where
  toFun w := lowerWord w.val
  invFun w := ⟨liftWord w, rfl⟩
  left_inv w := Subtype.ext (lift_lower w.val w.property)
  right_inv := lower_lift

private abbrev Zeros (n : ℕ) :=
  {b : Fin n → Bool // ∀ i j, i < j → b i = true → b j = true}

private def zerosTail {n : ℕ} (b : Zeros (n + 1)) : Zeros n :=
  ⟨Fin.tail b.val, fun i j hij => b.property i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)⟩

private def zerosCons {n : ℕ} (b : Zeros n) : Zeros (n + 1) := by
  refine ⟨Fin.cons false b.val, ?_⟩
  intro i j hij hi
  revert hij hi
  refine Fin.cases (by simp) (fun i => ?_) i
  refine Fin.cases (by simp) (fun j => ?_) j
  simpa using b.property i j

private def zerosEquiv (n : ℕ) : Zeros (n + 1) ≃ Unit ⊕ Zeros n where
  toFun b := if b.val 0 = true then .inl () else .inr (zerosTail b)
  invFun := Sum.elim (fun _ => ⟨fun _ => true, by simp⟩) zerosCons
  left_inv b := by
    by_cases h : b.val 0 = true
    · simp only [h, ite_eq_left, Sum.elim_inl]
      apply Subtype.ext
      funext i
      refine Fin.cases h.symm (fun i => ?_) i
      exact (b.property 0 i.succ (Fin.succ_pos i) h).symm
    · have hf : b.val 0 = false := Bool.eq_false_iff.mpr h
      simp only [ite_eq_right h, Sum.elim_inr]
      apply Subtype.ext
      change Fin.cons false (Fin.tail b.val) = b.val
      rw [← hf, Fin.cons_self_tail]
  right_inv b := by
    cases b with
    | inl u => cases u; rfl
    | inr b => simp [zerosCons, zerosTail]

private theorem zeros_card (n : ℕ) : Nat.card (Zeros n) = n + 1 := by
  induction n with
  | zero =>
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun b c => Subtype.ext (funext fun i => i.elim0)⟩, ?_⟩
    exact ⟨⟨fun i => i.elim0, fun i => i.elim0⟩⟩
  | succ n ih =>
    rw [Nat.card_congr (zerosEquiv n), Nat.card_sum, ih]
    simp [Nat.card_eq_fintype_card]; omega

private theorem zero_magnitudes {n : ℕ} (w : Word true (n + 1))
    (h : (w.val 0).2 = false) (i : Fin (n + 1)) : (w.val i).1 = 0 := by
  have h0 : (w.val 0).1 = 0 := Nat.le_zero.mp (w.property.bound 0)
  refine Fin.cases h0 (fun i => ?_) i
  exact Nat.le_zero.mp ((w.property.fall 0 i.succ (Fin.succ_pos i) h).trans h0.le)

private def zeroTail {n : ℕ} (w : Word true (n + 1))
    (h : (w.val 0).2 = false) : Zeros n := by
  refine ⟨fun i => (w.val i.succ).2, ?_⟩
  intro i j hij hi
  cases hj : (w.val j.succ).2 with
  | true => exact hj
  | false =>
    exact (w.property.separate rfl i.succ j.succ (Fin.succ_lt_succ_iff.mpr hij)
      hi hj (zero_magnitudes w h j.succ)).elim

private def zeroWord {n : ℕ} (b : Zeros n) : Word true (n + 1) := by
  refine ⟨Fin.cons (0, false) (fun i => (0, b.val i)), ?_⟩
  constructor
  · intro i
    refine Fin.cases (by simp) (fun i => by simp) i
  · intro i
    refine Fin.cases (by simp) (fun i => by simp) i
  · intro i j _ _
    have hi : (Fin.cons (α := fun _ => ℕ × Bool) (0, false) (fun i => (0, b.val i)) i).1 = 0 :=
      Fin.cases rfl (fun _ => rfl) i
    have hj : (Fin.cons (α := fun _ => ℕ × Bool) (0, false) (fun i => (0, b.val i)) j).1 = 0 :=
      Fin.cases rfl (fun _ => rfl) j
    simp [hi, hj]
  · intro _ i j hij hi hj
    revert hij hi hj
    refine Fin.cases (by simp) (fun i => ?_) i
    refine Fin.cases (by simp) (fun j => ?_) j
    simp only [Fin.cons_succ, Fin.succ_lt_succ_iff]
    intro hij hi hj
    have := b.property i j hij hi
    simp [hj] at this

private def unbarredEquiv (n : ℕ) : {w : Word true (n + 1) // ¬ (w.val 0).2 = true} ≃
    Zeros n where
  toFun w := zeroTail w.val (Bool.eq_false_iff.mpr w.property)
  invFun b := ⟨zeroWord b, by simp [zeroWord]⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · exact Prod.ext (zero_magnitudes w.val (Bool.eq_false_iff.mpr w.property) 0).symm
        (Bool.eq_false_iff.mpr w.property).symm
    · exact Prod.ext (zero_magnitudes w.val (Bool.eq_false_iff.mpr w.property) i.succ).symm rfl
  right_inv b := rfl

private theorem count_succ (n : ℕ) :
    signedInvAvoidCount (patterns true) (n + 1) =
      signedInvAvoidCount (patterns false) n + (n + 1) := by
  classical
  rw [count_form, count_form, ← Nat.card_congr
    (Equiv.sumCompl (fun w : Word true (n + 1) => (w.val 0).2 = true)),
    Nat.card_sum, Nat.card_congr (barredEquiv n), Nat.card_congr (unbarredEquiv n), zeros_card]

private abbrev otherPatterns : Finset SignedPattern2 :=
  {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩, ⟨.lt, false, false⟩}

private theorem wilf : signedInvAvoidCount (patterns true) =
    signedInvAvoidCount otherPatterns := by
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
  change ((∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns true, ¬ SignedInvSeqContains e p) ↔
    ((∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ otherPatterns, ¬ SignedInvSeqContains (flip e) p)
  simp only [hc]
  simp [patterns, otherPatterns]
  tauto

private theorem gf : ((1 - X) ^ 2 * (1 - 3 * X + X ^ 2)) *
    signedInvAvoidGF (patterns true) =
    1 - 3 * X + 2 * X ^ 2 - X ^ 3 := by
  let A := signedInvAvoidGF (patterns true)
  let C := signedInvAvoidGF (patterns false)
  let K : ℚ⟦X⟧ := mk fun n => ((n + 1 : ℕ) : ℚ)
  let H := X * K
  have hA : A = 1 + X * C + H := by
    ext n
    cases n with
    | zero => simp [A, H, coeff_signedInvAvoidGF, signedInvAvoidCount_zero]
    | succ n =>
      simp only [map_add, coeff_succ_X_mul, A, C, coeff_signedInvAvoidGF,
        coeff_one, Nat.succ_ne_zero, ite_false, zero_add, H, K, coeff_mk]
      exact_mod_cast count_succ n
  have hK : K * (1 - X) ^ 2 = 1 := by
    simpa [K, Nat.choose_one_right, Nat.add_comm] using
      (mk_add_choose_mul_one_sub_pow_eq_one ℚ 1)
  have hH : (1 - X) ^ 2 * H = X := by
    calc
      _ = X * (K * (1 - X) ^ 2) := by dsimp [H]; ring
      _ = _ := by rw [hK, mul_one]
  have hC : (1 - 3 * X + X ^ 2) * C = 1 - X :=
    signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_01.2
  change ((1 - X) ^ 2 * (1 - 3 * X + X ^ 2)) * A = _
  rw [hA]
  calc
    _ = (1 - X) ^ 2 * (1 - 3 * X + X ^ 2) +
        X * (1 - X) ^ 2 *
          ((1 - 3 * X + X ^ 2) * C) +
        (1 - 3 * X + X ^ 2) * ((1 - X) ^ 2 * H) := by ring
    _ = _ := by rw [hC, hH]; ring
end signedInvSeq_wilf_and_gf_b0b1_b00_0b1_01

open signedInvSeq_wilf_and_gf_b0b1_b00_0b1_01 in
/-- **Mansour–Safadi Theorem 3, class C16 (signed patterns 0̄1̄, 0̄0, 01̄, 01).** A signed inversion
sequence of length $n$ is a word $e_1 \cdots e_n$ with $e_k \in \{0, \bar 0, 1, \bar 1, \dots,
k - 1, \overline{k - 1}\}$. It avoids a length-2 signed pattern $\tau_1\tau_2$ (one of $00$, $01$,
$10$, each letter possibly barred) when no $i < j$ have $|e_i|$, $|e_j|$ in the same order as
$|\tau_1|$, $|\tau_2|$ with $e_i$, $e_j$ barred exactly when $\tau_1$, $\tau_2$ are. Write
$\bar I_n(B)$ for the set of signed inversion sequences of length $n$ that avoid every pattern in
$B$, and $F_B(x) = \sum_{n \ge 0} |\bar I_n(B)|\,x^n$ in $\mathbb{Q}[[x]]$. Let
$B_1 = \{\bar 0\bar 1, \bar 0 0, 0\bar 1, 01\}$ and $B_2 = \{\bar 0\bar 1, \bar 0 1, 0\bar 0, 01\}$.
Then $|\bar I_n(B_1)| = |\bar I_n(B_2)|$ for every $n \ge 0$, and
$(1 - x)^2 (1 - 3x + x^2)\,F_{B_1}(x) = 1 - 3x + 2x^2 - x^3$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C16) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b0b1_b00_0b1_01 :
    signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.eq, true, false⟩, ⟨.lt, false, true⟩,
        ⟨.lt, false, false⟩} =
      signedInvAvoidCount {⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.eq, false, true⟩,
          ⟨.lt, false, false⟩} ∧
    ((1 - X) ^ 2 * (1 - 3 * X + X ^ 2)) * signedInvAvoidGF {⟨.lt, true, true⟩, ⟨.eq, true, false⟩,
        ⟨.lt, false, true⟩, ⟨.lt, false, false⟩} =
      1 - 3 * X + 2 * X ^ 2 - X ^ 3 := by
  simpa only [patterns, otherPatterns, Bool.not_true, ite_true,
    Finset.insert_comm] using And.intro wilf gf

end

end MetaMathlibExt
