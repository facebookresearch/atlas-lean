/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.Trace3
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Bit lemmas for the bit-parallel reducibility check

Semantics of the bitset operations used by the reducibility check: periodic masks, digit
masks, masked shifts and delta swaps, stated with `Nat.testBit`.

## Main results

* `MetaMathlibExt.FourColor.Bits.testBit_periodic`: bit `i` of `periodic (p * m) p pat` is
  bit `i % p` of `pat`, for `i < p * m`.
* `MetaMathlibExt.FourColor.Bits.testBit_dmask`: bit `i` of a digit mask tests the base-3 digit
  `q` of `i`.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Bits

open Nat Trace3

/-- `rep p m = ∑_{j < m} 2^(j p)`, the repunit of period `p` with `m` ones. -/
def rep (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + 2 ^ p * rep p m

theorem rep_mul (p m : ℕ) : (2 ^ p - 1) * rep p m = 2 ^ (p * m) - 1 := by
  induction m with
  | zero => simp [rep]
  | succ m ih =>
    have h1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (p * m) := Nat.one_le_two_pow
    rw [rep, Nat.mul_add, Nat.mul_one, Nat.mul_left_comm, ih, Nat.mul_succ, Nat.pow_add,
      Nat.mul_sub_one, Nat.mul_comm (2 ^ (p * m))]
    have h3 : 2 ^ p ≤ 2 ^ p * 2 ^ (p * m) := Nat.le_mul_of_pos_right _ h2
    omega

theorem periodic_eq {p : ℕ} (hp : 0 < p) (m pat : ℕ) :
    periodic (p * m) p pat = pat * rep p m := by
  unfold periodic
  congr 1
  have hp1 : 0 < 2 ^ p - 1 := by
    have : 2 ≤ 2 ^ p := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) hp
    omega
  rw [← rep_mul, Nat.mul_div_cancel_left _ hp1]

theorem testBit_mul_rep {p pat : ℕ} (hpat : pat < 2 ^ p) (m i : ℕ) :
    (pat * rep p m).testBit i = (decide (i < p * m) && pat.testBit (i % p)) := by
  induction m generalizing i with
  | zero => simp [rep]
  | succ m ih =>
    have : pat * rep p (m + 1) = 2 ^ p * (pat * rep p m) + pat := by
      simp only [rep]; ring
    rw [this, testBit_two_pow_mul_add _ hpat]
    have hpm : p * (m + 1) = p * m + p := Nat.mul_succ p m
    split_ifs with h
    · simp only [Nat.mod_eq_of_lt h, hpm]
      simp
      omega
    · rw [ih]
      have h2 : (i - p) % p = i % p := by
        conv_rhs => rw [show i = (i - p) + p by omega]
        rw [Nat.add_mod_right]
      rw [h2, hpm]
      congr 1
      simp only [decide_eq_decide]
      omega

/-- **Bits of periodic masks**: for `0 < p` and `pat < 2 ^ p`, bit `i` of
`periodic (p * m) p pat` is set iff `i < p * m` and bit `i % p` of `pat` is set. -/
theorem testBit_periodic {p pat : ℕ} (hp : 0 < p) (hpat : pat < 2 ^ p) (m i : ℕ) :
    (periodic (p * m) p pat).testBit i = (decide (i < p * m) && pat.testBit (i % p)) := by
  rw [periodic_eq hp, testBit_mul_rep hpat]

theorem testBit_shiftLeft_two_pow_sub_one (a b j : ℕ) :
    ((2 ^ a - 1) <<< b).testBit j = (decide (b ≤ j) && decide (j - b < a)) := by
  simp [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]

theorem div_pow_mod (t q : ℕ) : t % 3 ^ (q + 1) / 3 ^ q = t / 3 ^ q % 3 := by
  rw [Nat.pow_succ, Nat.mod_mul_right_div_self]

/-- **Bits of digit masks**: for `q < D` and `v < 3`, bit `i` of `dmask D q v` is set iff
`i < 3 ^ D` and the base-3 digit `q` of `i` is `v`. -/
theorem testBit_dmask {D q v : ℕ} (hq : q < D) (hv : v < 3) (i : ℕ) :
    (dmask D q v).testBit i = (decide (i < 3 ^ D) && decide (i / 3 ^ q % 3 = v)) := by
  unfold dmask
  have hpow : 3 ^ D = 3 ^ (q + 1) * 3 ^ (D - (q + 1)) := by
    rw [← Nat.pow_add]; congr 1; omega
  have h3 : 0 < 3 ^ q := Nat.pow_pos (by norm_num)
  have hpat : (2 ^ 3 ^ q - 1) <<< (v * 3 ^ q) < 2 ^ 3 ^ (q + 1) := by
    rw [Nat.shiftLeft_eq]
    have : 2 ^ 3 ^ q - 1 < 2 ^ 3 ^ q := Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
    calc (2 ^ 3 ^ q - 1) * 2 ^ (v * 3 ^ q) < 2 ^ 3 ^ q * 2 ^ (v * 3 ^ q) :=
          Nat.mul_lt_mul_of_pos_right this (Nat.two_pow_pos _)
      _ = 2 ^ ((v + 1) * 3 ^ q) := by rw [← Nat.pow_add]; ring_nf
      _ ≤ 2 ^ 3 ^ (q + 1) := Nat.pow_le_pow_right (by norm_num) (by
          rw [Nat.pow_succ]; nlinarith)
  rw [hpow, testBit_periodic (Nat.pow_pos (by norm_num)) hpat,
    testBit_shiftLeft_two_pow_sub_one, ← hpow]
  congr 1
  rw [← div_pow_mod]
  set j := i % 3 ^ (q + 1)
  rw [← Bool.decide_and, decide_eq_decide]
  constructor
  · rintro ⟨h1, h2⟩
    apply le_antisymm
    · have e : v.succ * 3 ^ q = v * 3 ^ q + 3 ^ q := Nat.succ_mul v (3 ^ q)
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul h3).mpr (by omega))
    · exact (Nat.le_div_iff_mul_le h3).mpr h1
  · intro h
    constructor
    · rw [← h]; exact Nat.div_mul_le_self j (3 ^ q)
    · have := Nat.lt_mul_div_succ j h3
      rw [h] at this
      have h4 : v * 3 ^ q ≤ j := by rw [← h]; exact Nat.div_mul_le_self j (3 ^ q)
      have e : 3 ^ q * (v + 1) = v * 3 ^ q + 3 ^ q := by ring
      omega

theorem testBit_add_two_pow {j s : ℕ} (h : j.testBit s = false) (i : ℕ) :
    (j + 2 ^ s).testBit i = (j.testBit i || decide (i = s)) := by
  induction s generalizing j i with
  | zero =>
    have hj : j % 2 = 0 := by simpa [Nat.testBit_zero] using h
    cases i with
    | zero => simp [Nat.testBit_zero]; omega
    | succ i =>
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have : (j + 1) / 2 = j / 2 := by omega
      simp [this]
  | succ s ih =>
    have h' : (j / 2).testBit s = false := by rwa [← Nat.testBit_succ]
    have e : (j + 2 ^ (s + 1)) / 2 = j / 2 + 2 ^ s := by
      rw [Nat.pow_succ, Nat.mul_comm, Nat.add_mul_div_left _ _ (by norm_num)]
    cases i with
    | zero =>
      simp only [Nat.testBit_zero]
      have : (j + 2 ^ (s + 1)) % 2 = j % 2 := by rw [Nat.pow_succ]; omega
      simp [this]
    | succ i =>
      rw [Nat.testBit_succ, e, ih h', Nat.testBit_succ]
      simp

theorem testBit_sub_two_pow {j s : ℕ} (h : j.testBit s = true) (i : ℕ) :
    (j - 2 ^ s).testBit i = (j.testBit i && decide (i ≠ s)) := by
  have hp : 0 < 2 ^ s := Nat.two_pow_pos s
  have hr : j % 2 ^ (s + 1) / 2 ^ s = j / 2 ^ s % 2 := by
    rw [Nat.pow_succ, Nat.mod_mul_right_div_self]
  have hbit : j / 2 ^ s % 2 = 1 := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h; simpa using h
  have hge : 2 ^ s ≤ j % 2 ^ (s + 1) := by
    rw [hbit] at hr
    have := (Nat.le_div_iff_mul_le hp).mp (show 1 ≤ j % 2 ^ (s + 1) / 2 ^ s by omega)
    omega
  have hlt : j % 2 ^ (s + 1) < 2 ^ (s + 1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hj : j = 2 ^ (s + 1) * (j / 2 ^ (s + 1)) + j % 2 ^ (s + 1) := (Nat.div_add_mod _ _).symm
  have hc : j % 2 ^ (s + 1) - 2 ^ s < 2 ^ s := by rw [Nat.pow_succ] at hlt; omega
  have e : j - 2 ^ s = 2 ^ (s + 1) * (j / 2 ^ (s + 1)) + (j % 2 ^ (s + 1) - 2 ^ s) := by omega
  have h' : (j - 2 ^ s).testBit s = false := by
    rw [e, Nat.testBit_two_pow_mul_add _ (lt_trans hc (Nat.pow_lt_pow_right (by norm_num)
      (by omega)))]
    simp [Nat.testBit_lt_two_pow hc]
  have := testBit_add_two_pow h' i
  rw [Nat.sub_add_cancel (by omega)] at this
  rw [this]
  by_cases hi : i = s
  · subst hi; simp [h']
  · simp [hi]

theorem xor_two_pow (j s : ℕ) :
    j ^^^ 2 ^ s = if j.testBit s then j - 2 ^ s else j + 2 ^ s := by
  apply Nat.eq_of_testBit_eq
  intro i
  split_ifs with h
  · rw [testBit_sub_two_pow h]
    by_cases hi : i = s
    · subst hi; simp [h]
    · have : ¬ s = i := fun e => hi e.symm
      simp [hi, this]
  · rw [testBit_add_two_pow (by simpa using h)]
    by_cases hi : i = s
    · subst hi; simp [h]
    · have : ¬ s = i := fun e => hi e.symm
      simp [hi, this]

end Bits

end MetaMathlibExt.FourColor
