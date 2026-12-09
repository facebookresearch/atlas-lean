/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Set.Card
public import MathlibExt.NumberTheory.QuadraticIrrationalCFNonexistence
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import MathlibExt.NumberTheory.QuadraticIrrationalCFClassification
import MathlibExt.NumberTheory.SymmetricContinuantParity

/-!
# Unrealizable parity patterns for square-root continued fractions of even length

For even periods of length at least four with a positive symmetric interior, an unrealizable
parity pattern has an odd midpoint and an even prefix denominator. A weighted sum over the
remaining bits counts these patterns by tracking consecutive denominator parities.

Source: Jun Ho Lee, *Nonexistence of the Continued Fraction of a Quadratic Irrational
Number with a Given Sequence*, INTEGERS 26 (2026), Article A69, Theorem 4.
-/

namespace MetaMathlibExt

open scoped BigOperators

private def parityState : (n : ℕ) → (Fin n → ZMod 2) → ZMod 2 × ZMod 2
  | 0, _ => (1, 0)
  | n + 1, v =>
    let s := parityState n (Fin.init v)
    (v (Fin.last n) * s.1 + s.2, s.1)

private theorem parityState_nonzero (n : ℕ) (v : Fin n → ZMod 2) :
    (parityState n v).1 ≠ 0 ∨ (parityState n v).2 ≠ 0 := by
  induction n with
  | zero => simp [parityState]
  | succ n ih =>
    dsimp only [parityState]
    by_cases h : (parityState n (Fin.init v)).1 = 0
    · simpa [h] using ih (Fin.init v)
    · exact Or.inr h

private def weight (x : ZMod 2) : ℤ := 1 - 3 * if x = 0 then 1 else 0

private def evenCount (n : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n → ZMod 2 => (parityState n v).1 = 0).card

private theorem weight_step (p q : ZMod 2) (h : p ≠ 0 ∨ q ≠ 0) :
    weight q + weight (p + q) = -weight p := by
  exact (by decide : ∀ p q : ZMod 2, p ≠ 0 ∨ q ≠ 0 →
    weight q + weight (p + q) = -weight p) p q h

private theorem weighted_sum (n : ℕ) :
    (∑ v : Fin n → ZMod 2, weight (parityState n v).1) = (-1 : ℤ) ^ n := by
  induction n with
  | zero => simp [parityState, weight]
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (n + 1) => ZMod 2))
      (fun v => weight (parityState (n + 1) (Fin.snoc v.2 v.1)).1)
      (fun v => weight (parityState (n + 1) v).1)
      (by intro v; rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    have hu : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp only [parityState, Fin.init_snoc, Fin.snoc_last]
    simp only [hu, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), zero_mul,
      zero_add, one_mul]
    simp_rw [weight_step _ _ (parityState_nonzero n _)]
    rw [Finset.sum_neg_distrib, ih, pow_succ]
    ring

private theorem evenCount_formula (n : ℕ) :
    3 * (evenCount n : ℤ) = 2 ^ n - (-1) ^ n := by
  have h := weighted_sum n
  simp only [weight, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_pi_const, ZMod.card,
    nsmul_eq_mul, mul_one, Finset.sum_boole] at h
  change (2 ^ n : ℕ) - 3 * (evenCount n : ℤ) = (-1 : ℤ) ^ n at h
  push_cast at h
  linarith


private theorem parityState_den (n : ℕ) (v : Fin (n + 1) → ZMod 2) (a : ℕ → ℕ)
    (h : ∀ j : Fin (n + 1), (a (j.val + 1) : ZMod 2) = v j) :
    parityState (n + 1) v =
      ((convergentDen a (n + 1) : ZMod 2), (convergentDen a n : ZMod 2)) := by
  induction n with
  | zero =>
    simpa [parityState, convergentDen_zero, convergentDen_one] using
      congrArg (fun z : ZMod 2 => (z, (1 : ZMod 2))) (h 0).symm
  | succ n ih =>
    have hi : ∀ j : Fin (n + 1), (a (j.val + 1) : ZMod 2) = Fin.init v j :=
      fun j => h j.castSucc
    change (v (Fin.last (n + 1)) * (parityState (n + 1) (Fin.init v)).1 +
      (parityState (n + 1) (Fin.init v)).2, (parityState (n + 1) (Fin.init v)).1) = _
    rw [ih (Fin.init v) hi]
    simp only [← h (Fin.last (n + 1)), Fin.val_last, convergentDen_add_two,
      Nat.cast_add, Nat.cast_mul]

private theorem parityState_current (n : ℕ) (v : Fin n → ZMod 2) (a : ℕ → ℕ)
    (h : ∀ j : Fin n, (a (j.val + 1) : ZMod 2) = v j) :
    (parityState n v).1 = (convergentDen a n : ZMod 2) := by
  cases n with
  | zero => rfl
  | succ n => exact congrArg Prod.fst (parityState_den n v a h)

private theorem block_criterion (l : ℕ) (hl : Even l) (hl0 : 0 < l) (a : ℕ → ℕ)
    (hp : ∀ i, 1 ≤ i → i < l → 0 < a i)
    (hs : ∀ i, 1 ≤ i → i < l → a i = a (l - i)) :
    (∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b a l (2 * b)) ↔
      Even (a (l / 2)) ∨ Odd (convergentDen a (l / 2 - 1)) := by
  rw [sqrt_hasPeriodicCF_exists_iff_of_even l hl hl0 a hp hs]
  have hq : Odd (convergentDen a (l - 1)) ↔
      Odd (a (l / 2)) ∧ Odd (convergentDen a (l / 2 - 1)) := by
    rw [← Nat.odd_mul]
    simp only [Nat.odd_iff]
    rw [show _ % 2 = _ from convergentDen_parity_of_even l hl hl0 a hs]
  rw [hq, ← Nat.not_odd_iff_even]
  tauto

private theorem pattern_criterion (l n : ℕ) (hl : Even l) (hm : l / 2 = n + 1)
    (v : Fin (n + 1) → ZMod 2) :
    (∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < l → 0 < a i) ∧ (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
      (∀ j : Fin (n + 1), (a (j.val + 1) : ZMod 2) = v j) ∧
      ∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b a l (2 * b)) ↔
      v (Fin.last n) = 0 ∨ (parityState n (Fin.init v)).1 ≠ 0 := by
  have hl0 : 0 < l := by omega
  have ⟨k, hk⟩ := hl
  have hlen : l = 2 * (n + 1) := by omega
  have hc (a : ℕ → ℕ) (hp : ∀ i, 1 ≤ i → i < l → 0 < a i)
      (hs : ∀ i, 1 ≤ i → i < l → a i = a (l - i))
      (hb : ∀ j : Fin (n + 1), (a (j.val + 1) : ZMod 2) = v j) :
      (∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b a l (2 * b)) ↔
        v (Fin.last n) = 0 ∨ (parityState n (Fin.init v)).1 ≠ 0 := by
    rw [block_criterion l hl hl0 a hp hs, hm]
    have hi : ∀ j : Fin n, (a (j.val + 1) : ZMod 2) = Fin.init v j :=
      fun j => hb j.castSucc
    rw [parityState_current n (Fin.init v) a hi, ← hb (Fin.last n)]
    simp only [Fin.val_last, Nat.add_sub_cancel, ZMod.natCast_eq_zero_iff_even,
      ne_eq, ← Nat.not_even_iff_odd]
  constructor
  · rintro ⟨a, hp, hs, hb, he⟩
    exact (hc a hp hs hb).mp he
  · intro hv
    let a (i : ℕ) : ℕ := if hi : 1 ≤ i ∧ i < l then
      (v ⟨min (i - 1) (l - 1 - i), by omega⟩).val + 2 else 2
    have hp (i : ℕ) (h1 : 1 ≤ i) (hi : i < l) : 0 < a i := by
      dsimp only [a]
      rw [dite_eq_left (show 1 ≤ i ∧ i < l from ⟨h1, hi⟩)]
      omega
    have hs (i : ℕ) (h1 : 1 ≤ i) (hi : i < l) : a i = a (l - i) := by
      have h' : 1 ≤ l - i ∧ l - i < l := by omega
      dsimp only [a]
      rw [dite_eq_left (show 1 ≤ i ∧ i < l from ⟨h1, hi⟩), dite_eq_left h']
      have he : min (i - 1) (l - 1 - i) = min (l - i - 1) (l - 1 - (l - i)) := by
        rw [show l - 1 - (l - i) = i - 1 by omega,
          show l - i - 1 = l - 1 - i by omega, min_comm]
      exact congrArg (fun j : Fin (n + 1) => (v j).val + 2) (Fin.ext he)
    have hb (j : Fin (n + 1)) : (a (j.val + 1) : ZMod 2) = v j := by
      have hj : 1 ≤ j.val + 1 ∧ j.val + 1 < l := by omega
      have he : min (j.val + 1 - 1) (l - 1 - (j.val + 1)) = j.val := by
        rw [Nat.add_sub_cancel, min_eq_left (by omega)]
      dsimp only [a]
      rw [dite_eq_left hj]
      simp only [Nat.cast_add, ZMod.natCast_zmod_val]
      have hfin : (⟨min (j.val + 1 - 1) (l - 1 - (j.val + 1)), by omega⟩ :
          Fin (n + 1)) = j := Fin.ext he
      rw [hfin]
      simp only [Nat.cast_ofNat, show (2 : ZMod 2) = 0 from by decide, add_zero]
    exact ⟨a, hp, hs, hb, (hc a hp hs hb).mpr hv⟩

private theorem ncard_obstructed (n : ℕ) :
    Set.ncard {v : Fin (n + 1) → ZMod 2 |
      v (Fin.last n) = 1 ∧ (parityState n (Fin.init v)).1 = 0} = evenCount n := by
  let e : {v : Fin (n + 1) → ZMod 2 //
      v (Fin.last n) = 1 ∧ (parityState n (Fin.init v)).1 = 0} ≃
      {v : Fin n → ZMod 2 // (parityState n v).1 = 0} :=
    { toFun := fun v => ⟨Fin.init v.val, v.property.2⟩
      invFun := fun v => ⟨Fin.snoc v.val 1, by simpa using v.property⟩
      left_inv := by
        intro v
        apply Subtype.ext
        change Fin.snoc (Fin.init v.val) 1 = v.val
        simpa only [v.property.1] using Fin.snoc_init_self v.val
      right_inv := by
        intro v
        apply Subtype.ext
        change Fin.init (α := fun _ : Fin (n + 1) => ZMod 2) (Fin.snoc v.val 1) = v.val
        simp }
  rw [Set.ncard_ofPred, Nat.card_congr e, Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

@[expose] public section

/-- **Number of unrealizable parity patterns for $\sqrt{d}$, even length.** Let $l \ge 4$ be
even. Call a parity pattern $(v_1, \dots, v_{l/2}) \in (\mathbb{Z}/2)^{l/2}$ realizable if there
are positive integers $a_1, \dots, a_{l-1}$ with $a_i = a_{l-i}$ for $1 \le i \le l - 1$ and
$a_j \equiv v_j \pmod 2$ for $1 \le j \le l/2$, a natural number $d$ that is not a perfect square
and a natural number $a_0$ with $\sqrt{d} = [a_0; \overline{a_1, \dots, a_{l-1}, 2a_0}]$. If $B$
is the number of parity patterns that are not realizable, then
$3B = 2^{l/2 - 1} - (-1)^{l/2 - 1}$.

Source: Jun Ho Lee, *Nonexistence of the Continued Fraction of a Quadratic Irrational
Number with a Given Sequence*, INTEGERS 26 (2026), Article A69, Theorem 4
(`integers-2026-A69-thm-4`). -/
public theorem sqrt_periodicCF_obstruction_count_of_even (l : ℕ) (hl : Even l)
    (hl4 : 4 ≤ l) :
    3 * (Set.ncard {v : Fin (l / 2) → ZMod 2 | ¬∃ a : ℕ → ℕ,
        (∀ i, 1 ≤ i → i < l → 0 < a i) ∧ (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
        (∀ j : Fin (l / 2), (a ((j : ℕ) + 1) : ZMod 2) = v j) ∧
        ∃ d a₀ : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) a₀ a l (2 * a₀)} : ℤ) =
      2 ^ (l / 2 - 1) - (-1) ^ (l / 2 - 1)
    := by
  obtain ⟨n, hm⟩ : ∃ n, l / 2 = n + 1 := ⟨l / 2 - 1, by omega⟩
  rw [hm]
  have he : {v : Fin (n + 1) → ZMod 2 | ¬∃ a : ℕ → ℕ,
      (∀ i, 1 ≤ i → i < l → 0 < a i) ∧ (∀ i, 1 ≤ i → i < l → a i = a (l - i)) ∧
      (∀ j : Fin (n + 1), (a (j.val + 1) : ZMod 2) = v j) ∧
      ∃ d b : ℕ, ¬IsSquare d ∧ HasPeriodicCF √(d : ℝ) b a l (2 * b)} =
      {v : Fin (n + 1) → ZMod 2 |
        v (Fin.last n) = 1 ∧ (parityState n (Fin.init v)).1 = 0} := by
    ext v
    simp only [Set.mem_ofPred_eq, pattern_criterion l n hl hm v, not_or, not_not]
    exact and_congr ((by decide : ∀ x : ZMod 2, (¬x = 0) ↔ x = 1) _) Iff.rfl
  rw [he, ncard_obstructed]
  simpa using evenCount_formula n


end

end MetaMathlibExt
