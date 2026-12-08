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

/-!
# Signed inversion sequences avoiding {bar1bar0, bar0bar1, bar01, 0bar1} (class C50)

Both pattern sets have the same avoiders: the three common ascent patterns force every
barred entry to be zero, after which the fourth pattern of each set is vacuous. Decomposing
the common avoiders by their last entry gives the recurrence for their generating function.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74.
-/

namespace MetaMathlibExt

open Nat PowerSeries

namespace signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1

private abbrev Entry := ℕ × Bool

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, b⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩}

-- Every ascent is unbarred at both ends.
private def Allowed (x y : Entry) : Prop :=
  x.1 < y.1 → x.2 = false ∧ y.2 = false

private def Valid {n : ℕ} (e : Fin n → Entry) : Prop :=
  ∀ i j, i < j → Allowed (e i) (e j)

private abbrev Avoiders (n : ℕ) := {e : Fin n → Entry // (∀ i, (e i).1 ≤ i) ∧ Valid e}

private theorem pair_mem (x y : Entry) :
    ⟨compare x.1 y.1, x.2, y.2⟩ ∉
        ({⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩} :
          Finset SignedPattern2) ↔
      Allowed x y := by
  cases hx : x.2 <;> cases hy : y.2 <;>
    simp [Allowed, hx, hy, SignedPattern2.mk.injEq, compare_lt_iff_lt]

private theorem shared_iff {n : ℕ} (e : Fin n → Entry) :
    (∀ p ∈ ({⟨.lt, true, true⟩, ⟨.lt, true, false⟩, ⟨.lt, false, true⟩} :
      Finset SignedPattern2), ¬ SignedInvSeqContains e p) ↔ Valid e := by
  constructor
  · intro h i j hij
    exact (pair_mem _ _).mp fun hm => h _ hm ⟨i, j, hij, rfl, rfl, rfl⟩
  · rintro h p hm ⟨i, j, hij, ho, hs, ht⟩
    cases p
    exact (pair_mem _ _).mpr (h i j hij) (by simpa only [ho, hs, ht] using hm)

private theorem barred_zero {n : ℕ} {e : Fin n → Entry} (bound : ∀ i, (e i).1 ≤ i)
    (h : Valid e) {i : Fin n} (hi : (e i).2 = true) : (e i).1 = 0 := by
  cases n with
  | zero => exact i.elim0
  | succ n =>
    have h0 : (e 0).1 = 0 := Nat.le_zero.mp (bound 0)
    by_cases hi0 : i = 0
    · subst hi0
      exact h0
    · have hlt : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr hi0
      by_contra hne
      have hpos : 0 < (e i).1 := Nat.pos_of_ne_zero hne
      have hall := h 0 i hlt (by omega)
      exact absurd hall.2 (by simp [hi])

private theorem avoids_iff {n : ℕ} (b : Bool) (e : Fin n → Entry)
    (bound : ∀ i, (e i).1 ≤ i) :
    (∀ p ∈ patterns b, ¬ SignedInvSeqContains e p) ↔ Valid e := by
  constructor
  · intro h
    apply (shared_iff e).mp
    intro p hm hc
    apply h p _ hc
    simp only [patterns, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
    tauto
  · intro h p hm hc
    obtain ⟨i, j, hij, ho, hs, ht⟩ := hc
    have hmem : ⟨compare (e i).1 (e j).1, (e i).2, (e j).2⟩ ∈ patterns b := by
      rw [ho, hs, ht]
      exact hm
    simp only [patterns, Finset.mem_insert, Finset.mem_singleton,
      SignedPattern2.mk.injEq] at hmem
    rcases hmem with ⟨ho', hs', ht'⟩ | ⟨ho', hs', ht'⟩ | ⟨ho', hs', ht'⟩ | ⟨ho', hs', ht'⟩
    · rw [compare_gt_iff_gt] at ho'
      have hz := barred_zero bound h hs'
      omega
    · rw [compare_lt_iff_lt] at ho'
      have hcon := h i j hij ho'
      simp [hs'] at hcon
    · rw [compare_lt_iff_lt] at ho'
      have hcon := h i j hij ho'
      simp [hs'] at hcon
    · rw [compare_lt_iff_lt] at ho'
      have hcon := h i j hij ho'
      simp [ht'] at hcon

private theorem count_eq (b : Bool) (n : ℕ) :
    signedInvAvoidCount (patterns b) n = Nat.card (Avoiders n) :=
  Nat.card_congr
    (Equiv.subtypeEquivRight fun e =>
      ⟨fun h => ⟨h.1, (avoids_iff b e h.1).mp h.2⟩,
        fun h => ⟨h.1, (avoids_iff b e h.1).mpr h.2⟩⟩)

private instance avoidersFinite (n : ℕ) : Finite (Avoiders n) :=
  Finite.of_injective
    (fun (w : Avoiders n) (i : Fin n) =>
      ((⟨(w.val i).1, Nat.lt_succ_of_le (w.property.1 i)⟩ : Fin (i.val + 1)), (w.val i).2))
    (by
      intro u v h
      apply Subtype.ext
      funext i
      exact Prod.ext (congrArg (fun w => (w i).1.val) h) (congrArg (fun w => (w i).2) h))

private abbrev last {n : ℕ} (w : Avoiders (n + 1)) : Entry := w.val (Fin.last n)

private def snocWord {n : ℕ} (w : Avoiders n) (a : Entry) (ha : a.1 ≤ n)
    (hall : ∀ i, Allowed (w.val i) a) : Avoiders (n + 1) := by
  refine ⟨Fin.snoc w.val a, ?_, ?_⟩
  · intro i
    induction i using Fin.lastCases with
    | last => simpa using ha
    | cast i => simpa using w.property.1 i
  · intro i j hij
    induction j using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => exact (lt_irrefl _ hij).elim
      | cast i => simpa using hall i
    | cast j =>
      induction i using Fin.lastCases with
      | last => exact (not_lt_of_ge (Fin.le_last _) hij).elim
      | cast i => simpa using w.property.2 i j (Fin.castSucc_lt_castSucc_iff.mp hij)

private def dropLast {n : ℕ} (w : Avoiders (n + 1)) : Avoiders n :=
  ⟨Fin.init w.val, fun i => w.property.1 i.castSucc,
    fun i j h => w.property.2 i.castSucc j.castSucc (Fin.castSucc_lt_castSucc_iff.mpr h)⟩

private theorem drop_snoc {n : ℕ} (w : Avoiders n) (a : Entry) (ha : a.1 ≤ n)
    (hall : ∀ i, Allowed (w.val i) a) : dropLast (snocWord w a ha hall) = w := by
  apply Subtype.ext
  exact Fin.init_snoc (α := fun _ => Entry) a w.val

private theorem snoc_drop {n : ℕ} (w : Avoiders (n + 1)) (a : Entry) (ha : a.1 ≤ n)
    (hall : ∀ i, Allowed ((dropLast w).val i) a) (h : last w = a) :
    snocWord (dropLast w) a ha hall = w := by
  apply Subtype.ext
  change Fin.snoc (Fin.init w.val) a = w.val
  rw [← h, Fin.snoc_init_self]

private abbrev ZeroLast (n : ℕ) := {w : Avoiders (n + 1) // (last w).1 = 0}

private theorem allowed_zero (x : Entry) (s : Bool) : Allowed x (0, s) :=
  fun hlt => (Nat.not_lt_zero _ hlt).elim

private def zeroEquiv (n : ℕ) : ZeroLast n ≃ Avoiders n × Bool where
  toFun w := (dropLast w.val, (last w.val).2)
  invFun p := ⟨snocWord p.1 (0, p.2) (Nat.zero_le n) (fun i => allowed_zero _ _),
    by simp [last, snocWord]⟩
  left_inv w :=
    Subtype.ext (snoc_drop w.val (0, (last w.val).2) (Nat.zero_le n) (fun i => allowed_zero _ _)
      (Prod.ext w.property rfl))
  right_inv p := by
    refine Prod.ext (drop_snoc p.1 (0, p.2) (Nat.zero_le n) (fun i => allowed_zero _ _)) ?_
    simp [last, snocWord]

private theorem card_zero (n : ℕ) : Nat.card (ZeroLast n) = 2 * Nat.card (Avoiders n) := by
  have hB : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card, Fintype.card_bool]
  rw [Nat.card_congr (zeroEquiv n), Nat.card_prod, hB, mul_comm]

private abbrev PosLast (n : ℕ) := {w : Avoiders (n + 1) // 0 < (last w).1}

private abbrev UnbarredWords (n : ℕ) := {w : Avoiders n // ∀ i, (w.val i).2 = false}

private abbrev PosVals (n : ℕ) := {v : Fin (n + 1) // 0 < v.val}

private theorem drop_unbarred {n : ℕ} (w : Avoiders (n + 1)) (hpos : 0 < (last w).1) :
    ∀ i, ((dropLast w).val i).2 = false := by
  intro i
  cases hb : (w.val i.castSucc).2
  · exact hb
  · have hz : (w.val i.castSucc).1 = 0 := barred_zero w.property.1 w.property.2 hb
    have hlt : i.castSucc < Fin.last n := Fin.castSucc_lt_last i
    have hpos' : 0 < (w.val (Fin.last n)).1 := hpos
    have hall := w.property.2 i.castSucc (Fin.last n) hlt (by omega)
    simp [hb] at hall

private theorem last_unbarred {n : ℕ} (w : Avoiders (n + 1)) (hpos : 0 < (last w).1) :
    (last w).2 = false := by
  cases hb : (last w).2
  · rfl
  · have hz : (last w).1 = 0 := barred_zero w.property.1 w.property.2 hb
    simp [hz] at hpos

private def unbarredEquiv (n : ℕ) : UnbarredWords n ≃ ((i : Fin n) → Fin (i.val + 1)) where
  toFun w i := ⟨(w.val.val i).1, Nat.lt_succ_of_le (w.val.property.1 i)⟩
  invFun a :=
    ⟨⟨fun i => ((a i).val, false), fun i => Nat.le_of_lt_succ (a i).isLt,
      fun i j _ _ => ⟨rfl, rfl⟩⟩, fun _ => rfl⟩
  left_inv w := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    exact Prod.ext rfl (w.property i).symm
  right_inv a := rfl

private theorem card_unbarred (n : ℕ) : Nat.card (UnbarredWords n) = n ! := by
  rw [Nat.card_congr (unbarredEquiv n), Nat.card_pi]
  simp only [Nat.card_fin]
  rw [Fin.prod_univ_eq_prod_range fun i => i + 1, Finset.prod_range_add_one_eq_factorial]

private def posValsEquiv (n : ℕ) : PosVals n ≃ Fin n where
  toFun v := ⟨v.val.val - 1, by have h1 := v.val.isLt; have h2 := v.property; omega⟩
  invFun k := ⟨⟨k.val + 1, by have hk := k.isLt; omega⟩, by change 0 < k.val + 1; omega⟩
  left_inv v := by
    apply Subtype.ext
    apply Fin.ext
    change (v.val.val - 1) + 1 = v.val.val
    have h := v.property
    omega
  right_inv k := by
    apply Fin.ext
    change (k.val + 1) - 1 = k.val
    omega

private theorem card_posVals (n : ℕ) : Nat.card (PosVals n) = n := by
  rw [Nat.card_congr (posValsEquiv n), Nat.card_eq_fintype_card, Fintype.card_fin]

private def posEquiv (n : ℕ) : PosLast n ≃ UnbarredWords n × PosVals n where
  toFun w :=
    (⟨dropLast w.val, drop_unbarred w.val w.property⟩,
      ⟨⟨(last w.val).1, Nat.lt_succ_of_le (w.val.property.1 (Fin.last n))⟩, by
        change 0 < (last w.val).1
        exact w.property⟩)
  invFun p :=
    ⟨snocWord p.1.val (p.2.val.val, false) (Nat.le_of_lt_succ p.2.val.isLt)
        (fun i _ => ⟨p.1.property i, rfl⟩),
      by simpa only [last, snocWord, Fin.snoc_last] using p.2.property⟩
  left_inv w :=
    Subtype.ext (snoc_drop w.val ((last w.val).1, false) (w.val.property.1 (Fin.last n))
      (fun i _ => ⟨drop_unbarred w.val w.property i, rfl⟩)
      (Prod.ext rfl (last_unbarred w.val w.property)))
  right_inv p := by
    refine Prod.ext ?_ ?_
    · exact Subtype.ext (drop_snoc p.1.val (p.2.val.val, false) (Nat.le_of_lt_succ p.2.val.isLt)
        (fun i _ => ⟨p.1.property i, rfl⟩))
    · apply Subtype.ext
      rw [Fin.ext_iff]
      simp only [last, snocWord, Fin.snoc_last]

private theorem card_pos (n : ℕ) : Nat.card (PosLast n) = n ! * n := by
  rw [Nat.card_congr (posEquiv n), Nat.card_prod, card_unbarred, card_posVals]

private theorem card_succ (n : ℕ) :
    Nat.card (Avoiders (n + 1)) = 2 * Nat.card (Avoiders n) + n ! * n := by
  classical
  have hsplit : Avoiders (n + 1) ≃ ZeroLast n ⊕ {w : Avoiders (n + 1) // ¬ (last w).1 = 0} :=
    (Equiv.sumCompl (fun w : Avoiders (n + 1) => (last w).1 = 0)).symm
  have hpos : {w : Avoiders (n + 1) // ¬ (last w).1 = 0} ≃ PosLast n :=
    Equiv.subtypeEquivRight fun w => ⟨Nat.pos_of_ne_zero, fun h => by omega⟩
  rw [Nat.card_congr hsplit, Nat.card_sum, Nat.card_congr hpos, card_zero, card_pos]

private theorem recurrence (n : ℕ) :
    signedInvAvoidCount (patterns true) (n + 1) + n ! =
      2 * signedInvAvoidCount (patterns true) n + (n + 1)! := by
  rw [count_eq, count_eq, card_succ, Nat.factorial_succ]
  ring

end signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1

open signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1 in
/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, \bar01, 0\bar1\}$.** For a set
$B$ of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, \bar01, 0\bar1\}$ and $C = \{\bar10, \bar0\bar1, \bar01, 0\bar1\}$.
Then $|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and
$(1 - 2x) F_B(x) = (1 - x) \sum_{j \ge 0} j!\, x^j$, that is,
$F_B(x) = \frac{1 - x}{1 - 2x} \sum_{j \ge 0} j!\, x^j$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C50) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_b01_0b1 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, true⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
          ⟨.lt, false, true⟩} ∧
    (1 - 2 * X) * signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, true, false⟩,
        ⟨.lt, false, true⟩} =
      (1 - X) * PowerSeries.mk fun j => (j ! : ℚ) := by
  constructor
  · funext n
    exact (count_eq true n).trans (count_eq false n).symm
  · let F := signedInvAvoidGF (patterns true)
    let G : ℚ⟦X⟧ := PowerSeries.mk fun j => (j ! : ℚ)
    change (1 - 2 * X) * F = (1 - X) * G
    have expand : (1 - 2 * X) * F = F - X * F - X * F := by ring
    have rexpand : (1 - X) * G = G - X * G := by ring
    rw [expand, rexpand]
    ext n
    cases n with
    | zero =>
      simp only [map_sub, coeff_zero_X_mul, F, G, coeff_signedInvAvoidGF,
        signedInvAvoidCount_zero, coeff_mk, Nat.factorial_zero, Nat.cast_one, sub_zero]
    | succ n =>
      simp only [map_sub, coeff_succ_X_mul, F, G, coeff_signedInvAvoidGF, coeff_mk]
      have h : ((signedInvAvoidCount (patterns true) (n + 1) : ℕ) : ℚ) + ((n ! : ℕ) : ℚ) =
          2 * ((signedInvAvoidCount (patterns true) n : ℕ) : ℚ) +
            (((n + 1)! : ℕ) : ℚ) := by
        exact_mod_cast recurrence n
      linarith

end MetaMathlibExt
