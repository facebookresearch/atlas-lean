/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Rat.Defs
import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring


/-!
# OEIS A357513 supercongruence

This module defines the numerator sequence `a` and proves its supercongruence for
primes `p ≥ 3` with `p ≠ 7`. The proof expands the binomial products modulo `p⁴`,
reflects the fifth reciprocal-power sum, applies the finite-field sixth-power sum,
and clears denominators. The primes `3` and `5` are checked directly.

Statement reference: O. Kutal, A357513_conjecture, Proof.lean at
59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA357513Wanted

open Finset

/-- Numerator of harmonic-like binomial sums. -/
def a (n : ℕ) : ℕ :=
  (∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ 3).num.natAbs

/-- `a(p-1) ≡ 0 (mod p⁴)` for primes `p ≥ 3`, `p ≠ 7`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def a357513_supercongruence : Prop :=
  ∀ (p : ℕ) (_hp : p.Prime) (_h_ge3 : p ≥ 3) (_h_neq7 : p ≠ 7),
    (a (p - 1) : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 4]

private theorem nilpotent_recurrence {R : Type*} [CommRing R] (q x : R)
    (hq : q ^ 4 = 0) :
    (q - x) ^ 2 * (q + x - 1) ^ 2 * (q ^ 2 * (x - 1) - 2 * q ^ 3) =
      x * (x - 1) ^ 3 * (q ^ 2 * x - 2 * q ^ 3) := by
  have h5 : q ^ 5 = 0 := by rw [pow_succ, hq, zero_mul]
  have h6 : q ^ 6 = 0 := by rw [pow_succ, h5, zero_mul]
  have h7 : q ^ 7 = 0 := by rw [pow_succ, h6, zero_mul]
  ring_nf
  simp [hq, h5, h6, h7]

private theorem nilpotent_reflection {R : Type*} [CommRing R] (q x : R)
    (hq : q ^ 4 = 0) :
    q ^ 2 * (x * (q - x) ^ 5 + x ^ 6) + 5 * q ^ 3 * (q - x) ^ 5 = 0 := by
  have h5 : q ^ 5 = 0 := by rw [pow_succ, hq, zero_mul]
  have h6 : q ^ 6 = 0 := by rw [pow_succ, h5, zero_mul]
  have h7 : q ^ 7 = 0 := by rw [pow_succ, h6, zero_mul]
  have h8 : q ^ 8 = 0 := by rw [pow_succ, h7, zero_mul]
  ring_nf
  simp [hq, h5, h6, h7, h8]

private theorem sixth_inverse_sum (p : ℕ) [Fact p.Prime] (hp8 : 8 ≤ p) :
    (∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ 6) = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero p := ⟨hp.ne_zero⟩
  let e : ZMod p ≃ ZMod p :=
    { toFun := fun x => x⁻¹, invFun := fun x => x⁻¹,
      left_inv := inv_inv, right_inv := inv_inv }
  have hf : (∑ x : ZMod p, x⁻¹ ^ 6) = 0 := by
    change (∑ x : ZMod p, (e x) ^ 6) = 0
    rw [e.sum_comp (fun x : ZMod p => x ^ 6)]
    exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) 6 (by simp; omega)
  have hn : (∑ k ∈ range p, (k : ZMod p)⁻¹ ^ 6) = 0 := by
    rw [sum_range]
    exact (Fintype.sum_equiv (ZMod.finEquiv p).toEquiv
      (fun x => ((x.val : ℕ) : ZMod p)⁻¹ ^ 6)
      (fun x => x⁻¹ ^ 6) (fun x => by
        cases p with
        | zero => exact (hp.ne_zero rfl).elim
        | succ p =>
          congr 2
          apply Fin.ext
          change x.val % (p + 1) = x.val
          exact Nat.mod_eq_of_lt x.isLt)).trans hf
  have hI : range p = insert 0 (Icc 1 (p - 1)) := by
    ext k
    simp only [mem_range, mem_insert, mem_Icc]
    omega
  rw [hI, sum_insert (by simp), Nat.cast_zero, inv_zero, zero_pow (by decide), zero_add] at hn
  exact hn

private theorem binomial_recurrence (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k)
    (hkn : k ≤ n) :
    k ^ 2 * (n.choose k * (n + k).choose k) =
      (n + 1 - k) * (n + k) * (n.choose (k - 1) * (n + k - 1).choose (k - 1)) := by
  have h1 := Nat.choose_mul (n := n) (k := k) (s := 1) hk
  simp only [Nat.choose_one_right] at h1
  have h2 := Nat.choose_mul_succ_eq (n - 1) (k - 1)
  rw [Nat.sub_add_cancel hn] at h2
  have h3 := Nat.add_one_mul_choose_eq (n + k - 1) (k - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n + k), Nat.sub_add_cancel hk] at h3
  have hind : n - (k - 1) = n + 1 - k := by omega
  rw [hind] at h2
  calc
    _ = (n.choose k * k) * ((n + k).choose k * k) := by ring
    _ = (n * (n - 1).choose (k - 1)) * ((n + k) * (n + k - 1).choose (k - 1)) := by
      rw [h1, ← h3]
    _ = ((n - 1).choose (k - 1) * n) * ((n + k) * (n + k - 1).choose (k - 1)) := by ring
    _ = _ := by rw [h2]; ring

private theorem binomial_square (p k : ℕ) (hp : p.Prime)
    (hk1 : 1 ≤ k) (hkp : k < p) :
    (k : ZMod (p ^ 4)) ^ 3 *
        ((p - 1).choose k * (p - 1 + k).choose k : ℕ) ^ 2 =
      (p : ZMod (p ^ 4)) ^ 2 * k - 2 * (p : ZMod (p ^ 4)) ^ 3 := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hq : (p : ZMod (p ^ 4)) ^ 4 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst k
      simp only [Nat.zero_add, Nat.choose_one_right, Nat.cast_mul, Nat.cast_one,
        one_pow, one_mul, Nat.sub_add_cancel hp1, Nat.cast_sub hp1]
      ring_nf
      simp [hq]
    · have hk : 1 ≤ k := by omega
      have huk : IsUnit (k : ZMod (p ^ 4)) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have huk1 : IsUnit ((k + 1 : ℕ) : ZMod (p ^ 4)) :=
        (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
          (Nat.not_dvd_of_pos_of_lt (by omega) hkp)
      have hi := ih hk (by omega)
      have hn : 1 ≤ p - 1 := by omega
      have hrec := binomial_recurrence (p - 1) (k + 1) hn (by omega) (by omega)
      have hrecR :
          ((k + 1 : ℕ) : ZMod (p ^ 4)) ^ 2 *
              (((p - 1).choose (k + 1) * (p - 1 + (k + 1)).choose (k + 1) : ℕ) : ZMod (p ^ 4)) =
            ((p : ZMod (p ^ 4)) - (k + 1)) * ((p : ZMod (p ^ 4)) + k) *
              (((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) := by
        have hind1 : p - 1 + 1 - (k + 1) = p - (k + 1) := by omega
        have hind2 : p - 1 + (k + 1) = p + k := by omega
        have hind3 : p + k - 1 = p - 1 + k := by omega
        rw [hind1, hind2, hind3, Nat.add_sub_cancel] at hrec
        have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ 4))) hrec
        simpa only [hind2, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub (by omega : k + 1 ≤ p),
          Nat.cast_add, Nat.cast_one] using hcast
      apply (huk1.mul (huk.pow 3)).mul_left_cancel
      calc
        _ = (k : ZMod (p ^ 4)) ^ 3 *
            (((k + 1 : ℕ) : ZMod (p ^ 4)) ^ 2 *
              (((p - 1).choose (k + 1) * (p - 1 + (k + 1)).choose (k + 1) : ℕ) :
                ZMod (p ^ 4))) ^ 2 := by ring
        _ = ((p : ZMod (p ^ 4)) - (k + 1)) ^ 2 * ((p : ZMod (p ^ 4)) + k) ^ 2 *
            ((k : ZMod (p ^ 4)) ^ 3 *
              (((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) ^ 2) := by
          rw [hrecR]
          ring
        _ = ((p : ZMod (p ^ 4)) - (k + 1)) ^ 2 * ((p : ZMod (p ^ 4)) + k) ^ 2 *
            ((p : ZMod (p ^ 4)) ^ 2 * k - 2 * (p : ZMod (p ^ 4)) ^ 3) := by rw [hi]
        _ = _ := by
          simpa only [Nat.cast_add, Nat.cast_one, ← add_assoc, add_sub_cancel_right] using
            nilpotent_recurrence (p : ZMod (p ^ 4)) ((k : ZMod (p ^ 4)) + 1) hq

private theorem inverse_reflection (p k : ℕ) (hp : p.Prime) (hk1 : 1 ≤ k) (hkp : k < p) :
    (p : ZMod (p ^ 4)) ^ 2 *
        ((k : ZMod (p ^ 4))⁻¹ ^ 5 + ((p - k : ℕ) : ZMod (p ^ 4))⁻¹ ^ 5) =
      -5 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4))⁻¹ ^ 6 := by
  let q : ZMod (p ^ 4) := p
  let x : ZMod (p ^ 4) := k
  let y : ZMod (p ^ 4) := p - k
  have hydef : y = ((p - k : ℕ) : ZMod (p ^ 4)) := (Nat.cast_sub hkp.le).symm
  have hx : IsUnit x :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt (by omega) hkp)
  have hy : IsUnit y := by
    rw [hydef]
    exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
  have hxi := ZMod.mul_inv_of_unit x hx
  have hyi := ZMod.mul_inv_of_unit y hy
  have hq : q ^ 4 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [← hydef]
  change q ^ 2 * (x⁻¹ ^ 5 + y⁻¹ ^ 5) = -5 * q ^ 3 * x⁻¹ ^ 6
  rw [neg_mul, neg_mul]
  apply eq_neg_of_add_eq_zero_left
  change q ^ 2 * (x⁻¹ ^ 5 + y⁻¹ ^ 5) + 5 * q ^ 3 * x⁻¹ ^ 6 = 0
  apply ((hx.pow 6).mul (hy.pow 5)).mul_left_cancel
  rw [mul_zero]
  calc
    _ = q ^ 2 * (x * y ^ 5 * (x * x⁻¹) ^ 5 + x ^ 6 * (y * y⁻¹) ^ 5) +
        5 * q ^ 3 * y ^ 5 * (x * x⁻¹) ^ 6 := by ring
    _ = q ^ 2 * (x * y ^ 5 + x ^ 6) + 5 * q ^ 3 * y ^ 5 := by rw [hxi, hyi]; ring
    _ = 0 := nilpotent_reflection q x hq

private theorem lift_vanishing (p : ℕ) (hp : p.Prime) (x : ZMod (p ^ 4))
    (h : x.cast = (0 : ZMod p)) : (p : ZMod (p ^ 4)) ^ 3 * x = 0 := by
  have : NeZero (p ^ 4) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
  have hx : (x.val : ZMod p) = 0 := by
    have h' : f x = 0 := by simpa only [f, ZMod.castHom_apply] using h
    rw [← ZMod.natCast_zmod_val x, map_natCast] at h'
    exact h'
  obtain ⟨c, hc⟩ := (ZMod.natCast_eq_zero_iff x.val p).1 hx
  rw [← ZMod.natCast_zmod_val x, hc, Nat.cast_mul, ← mul_assoc, ← pow_succ,
    ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private theorem sixth_sum_lift (p : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) :
    (p : ZMod (p ^ 4)) ^ 3 *
      (∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ 6) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
  have himage :
      f (∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ 6) =
        ∑ k ∈ Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ 6 := by
    rw [map_sum]
    apply sum_congr rfl
    intro k hk
    have hkp : k < p := by have h := mem_Icc.mp hk; omega
    have hk1 : 0 < k := (mem_Icc.mp hk).1
    have hu : IsUnit (k : ZMod (p ^ 4)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
        (Nat.not_dvd_of_pos_of_lt hk1 hkp)
    have hi : f ((k : ZMod (p ^ 4))⁻¹) = (k : ZMod p)⁻¹ := by
      have hne : (k : ZMod p) ≠ 0 := fun h =>
        Nat.not_dvd_of_pos_of_lt hk1 hkp ((ZMod.natCast_eq_zero_iff k p).1 h)
      apply mul_left_cancel₀ hne
      have hmul := congrArg f (ZMod.mul_inv_of_unit (k : ZMod (p ^ 4)) hu)
      rw [map_mul, map_natCast, map_one] at hmul
      rw [hmul, mul_inv_cancel₀ hne]
    rw [map_pow, hi]
  apply lift_vanishing p hp
  simpa only [f, ZMod.castHom_apply] using himage.trans (sixth_inverse_sum p hp8)

private theorem fifth_sum_lift (p : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) :
    (p : ZMod (p ^ 4)) ^ 2 *
      (∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ 5) = 0 := by
  let s := Icc 1 (p - 1)
  have href : (∑ k ∈ s, ((p - k : ℕ) : ZMod (p ^ 4))⁻¹ ^ 5) =
      ∑ k ∈ s, (k : ZMod (p ^ 4))⁻¹ ^ 5 := by
    apply sum_bij (fun k _ => p - k)
    · intro k hk
      have h := mem_Icc.mp hk
      apply mem_Icc.mpr
      omega
    · intro a ha b hb hab
      have h1 := mem_Icc.mp ha
      have h2 := mem_Icc.mp hb
      omega
    · intro k hk
      have h := mem_Icc.mp hk
      refine ⟨p - k, mem_Icc.mpr (by omega), by omega⟩
    · intro k hk
      rfl
  have hsum : (∑ k ∈ s, (p : ZMod (p ^ 4)) ^ 2 *
        ((k : ZMod (p ^ 4))⁻¹ ^ 5 + ((p - k : ℕ) : ZMod (p ^ 4))⁻¹ ^ 5)) =
      ∑ k ∈ s, -5 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4))⁻¹ ^ 6 := by
    apply sum_congr rfl
    intro k hk
    have h := mem_Icc.mp hk
    exact inverse_reflection p k hp h.1 (by omega)
  rw [← mul_sum, sum_add_distrib, href, ← mul_sum] at hsum
  have h6 := sixth_sum_lift p hp hp8
  change (p : ZMod (p ^ 4)) ^ 3 * (∑ k ∈ s, (k : ZMod (p ^ 4))⁻¹ ^ 6) = 0 at h6
  have h2 : IsUnit (2 : ZMod (p ^ 4)) :=
    (ZMod.isUnit_natCast_iff_not_dvd_pow (a := 2) hp (by decide)).2
      (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  apply h2.mul_left_cancel
  rw [mul_zero]
  linear_combination hsum - 5 * h6

private theorem binomial_sum_zero (p : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) :
    (∑ k ∈ Icc 1 (p - 1),
      ((((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) ^ 2 *
        (k : ZMod (p ^ 4))⁻¹ ^ 3)) = 0 := by
  have heq :
      (∑ k ∈ Icc 1 (p - 1),
        ((((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) ^ 2 *
          (k : ZMod (p ^ 4))⁻¹ ^ 3)) =
        (p : ZMod (p ^ 4)) ^ 2 * (∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ 5) -
          2 * (p : ZMod (p ^ 4)) ^ 3 * (∑ k ∈ Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ 6) := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro k hk
    have h := mem_Icc.mp hk
    have hkp : k < p := by omega
    have hu : IsUnit (k : ZMod (p ^ 4)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
        (Nat.not_dvd_of_pos_of_lt h.1 hkp)
    have hki := ZMod.mul_inv_of_unit (k : ZMod (p ^ 4)) hu
    have hb := binomial_square p k hp h.1 hkp
    calc
      _ = ((k : ZMod (p ^ 4)) ^ 3 *
          (((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) ^ 2) *
          (k : ZMod (p ^ 4))⁻¹ ^ 6 := by
        calc
          _ = (((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) ^ 2 *
              (k : ZMod (p ^ 4))⁻¹ ^ 3 * ((k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹) ^ 3 := by
            rw [hki]
            ring
          _ = _ := by ring
      _ = ((p : ZMod (p ^ 4)) ^ 2 * k - 2 * (p : ZMod (p ^ 4)) ^ 3) *
          (k : ZMod (p ^ 4))⁻¹ ^ 6 := by rw [hb]
      _ = (p : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4))⁻¹ ^ 5 *
          ((k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹) -
          2 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4))⁻¹ ^ 6 := by ring
      _ = _ := by rw [hki, mul_one]
  rw [heq, fifth_sum_lift p hp hp8, mul_assoc, sixth_sum_lift p hp hp8, mul_zero, sub_self]

private theorem clear_denominators (n : ℕ) :
    (∑ k ∈ Icc 1 n, ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) / k ^ 3) =
      ((∑ k ∈ Icc 1 n, (n.choose k * (n + k).choose k) ^ 2 * (n.factorial / k) ^ 3 : ℕ) : ℚ) /
        (n.factorial : ℚ) ^ 3 := by
  have hF : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  apply (eq_div_iff (pow_ne_zero 3 hF)).2
  rw [sum_mul, Nat.cast_sum]
  apply sum_congr rfl
  intro k hk
  have h := mem_Icc.mp hk
  have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hd := Nat.div_mul_cancel (Nat.dvd_factorial (by omega : 0 < k) h.2)
  have hprod : (n.factorial / k : ℕ) * (k : ℚ) = (n.factorial : ℚ) := by
    exact_mod_cast hd
  rw [← hprod]
  push_cast
  field_simp

private theorem cleared_sum_zero (p : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) :
    ((∑ k ∈ Icc 1 (p - 1),
      ((p - 1).choose k * (p - 1 + k).choose k) ^ 2 * ((p - 1).factorial / k) ^ 3 : ℕ) :
      ZMod (p ^ 4)) = 0 := by
  have heq :
      (∑ k ∈ Icc 1 (p - 1),
        (((p - 1).choose k * (p - 1 + k).choose k) ^ 2 * ((p - 1).factorial / k) ^ 3 : ℕ)) =
        (p - 1).factorial ^ 3 *
          (∑ k ∈ Icc 1 (p - 1),
            ((((p - 1).choose k * (p - 1 + k).choose k : ℕ) : ZMod (p ^ 4)) ^ 2 *
              (k : ZMod (p ^ 4))⁻¹ ^ 3)) := by
    rw [Nat.cast_sum, mul_sum]
    apply sum_congr rfl
    intro k hk
    have h := mem_Icc.mp hk
    have hkp : k < p := by omega
    have hu : IsUnit (k : ZMod (p ^ 4)) :=
      (ZMod.isUnit_natCast_iff_not_dvd_pow hp (by decide)).2
        (Nat.not_dvd_of_pos_of_lt h.1 hkp)
    have hki := ZMod.mul_inv_of_unit (k : ZMod (p ^ 4)) hu
    have hd := Nat.div_mul_cancel (Nat.dvd_factorial (by omega : 0 < k) h.2)
    have hprod : (((p - 1).factorial / k : ℕ) : ZMod (p ^ 4)) * k = (p - 1).factorial := by
      simpa only [Nat.cast_mul] using congrArg (fun n : ℕ => (n : ZMod (p ^ 4))) hd
    have hc : (((p - 1).factorial / k : ℕ) : ZMod (p ^ 4)) =
        (p - 1).factorial * (k : ZMod (p ^ 4))⁻¹ := by
      calc
        _ = (((p - 1).factorial / k : ℕ) : ZMod (p ^ 4)) *
            ((k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹) := by rw [hki, mul_one]
        _ = _ := by rw [← mul_assoc, hprod]
    push_cast
    rw [hc]
    ring
  rw [heq, binomial_sum_zero p hp hp8, mul_zero]

private theorem large_prime_case (p : ℕ) (hp : p.Prime) (hp8 : 8 ≤ p) :
    (a (p - 1) : ℤ) ≡ 0 [ZMOD (p : ℤ) ^ 4] := by
  let N : ℕ := ∑ k ∈ Icc 1 (p - 1),
    ((p - 1).choose k * (p - 1 + k).choose k) ^ 2 * ((p - 1).factorial / k) ^ 3
  let D : ℕ := (p - 1).factorial ^ 3
  have hN : (p : ℤ) ^ 4 ∣ (N : ℤ) := by
    have hzero : (N : ZMod (p ^ 4)) = 0 := cleared_sum_zero p hp hp8
    have hdiv := (ZMod.natCast_eq_zero_iff N (p ^ 4)).1 hzero
    exact_mod_cast hdiv
  have hD0 : (D : ℤ) ≠ 0 := by exact_mod_cast pow_ne_zero 3 (Nat.factorial_ne_zero (p - 1))
  obtain ⟨c, hnum, hden⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den (N : ℤ) hD0
  simp only [Int.cast_natCast] at hnum hden
  have hcop : IsCoprime ((p : ℤ) ^ 4) (D : ℤ) := by
    have h := hp.coprime_factorial_of_lt (by omega : p - 1 < p)
    exact_mod_cast (h.pow_left 4).pow_right 3 |>.isCoprime
  have hdc : c ∣ (D : ℤ) := ⟨_, hden⟩
  have hcc : IsCoprime ((p : ℤ) ^ 4) c := hcop.of_isCoprime_of_dvd_right hdc
  have hn : (p : ℤ) ^ 4 ∣ ((N : ℚ) / (D : ℚ)).num := by
    apply hcc.dvd_of_dvd_mul_left
    rw [← hnum]
    exact hN
  apply Int.modEq_zero_iff_dvd.mpr
  rw [a, clear_denominators, ← Nat.cast_pow]
  exact Int.dvd_natAbs.mpr hn

/--
Claimed to hold (unrefereed): Both congruence targets hold.
The pinned upstream key congruence and sufficiency
proof were replayed, and necessity plus the exact iff were kernel-checked against verbatim
repository definitions in Lean 4.36, with only the standard axioms. The statement is separately
compiled with repository Lean 4.35; no proof is imported.
This target is claimed to hold (unrefereed): The m=1
specialization of the kernel-checked exact iff gives the specific congruence for primes p >= 3
with p != 7; the excluded primes are exactly 2 and 7. Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/
public theorem a357513_supercongruence_holds : a357513_supercongruence
    := by
  intro p hp h_ge3 h_neq7
  by_cases hp8 : 8 ≤ p
  · exact large_prime_case p hp hp8
  · have hp7 : p ≤ 7 := by omega
    interval_cases p
    · norm_num [a, sum_Icc_succ_top, Nat.choose, Int.ModEq]
    · norm_num at hp
    · norm_num [a, sum_Icc_succ_top, Nat.choose, Int.ModEq]
    · norm_num at hp
    · exact (h_neq7 rfl).elim

end MathlibExt.NumberTheory.OeisA357513Wanted
