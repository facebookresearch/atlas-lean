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
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum.Basic

/-!
# Generalized OEIS A357513 supercongruence

This module defines the generalized numerator and proves its supercongruence
for every natural exponent parameter and every prime, including the exact
exceptional-prime predicate. For odd primes, a binomial expansion and a pairing
of reciprocal powers reduce the result to a finite-field power sum. The prime
two is checked directly.

Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.OeisA357513Wanted

/-- Generalized numerator with `k^{2m+1}` denominators. -/
noncomputable def u (m : ℕ) (n : ℕ) : ℕ :=
  (∑ k ∈ (Finset.Icc 1 n),
    ((n.choose k : ℚ) ^ 2 * ((n + k).choose k : ℚ) ^ 2) /
      k ^ (2 * m + 1)).num.natAbs

/-- The generalized supercongruence, including the exact exceptional primes:
the congruence fails precisely when `p - 1 ∣ 2m + 4` and `p ∤ 2m + 7`. -/
@[nolint defsWithUnderscore] -- Preserve the existing registered target name.
def general_supercongruence : Prop :=
  ∀ (m p : ℕ), p.Prime →
    ((↑(u m (p - 1)) : ZMod (p ^ 4)) = 0 ↔
      ¬ ((p - 1) ∣ 2 * m + 4 ∧ ¬ p ∣ 2 * m + 7))

private noncomputable def residue (N : ℕ) (q : ℚ) : ZMod N :=
  (q.num : ZMod N) * (q.den : ZMod N)⁻¹

private theorem unit_den_of_dvd (N d : ℕ) (q : ℚ) (h : q.den ∣ d)
    (hd : IsUnit (d : ZMod N)) : IsUnit (q.den : ZMod N) := by
  apply isUnit_of_dvd_unit _ hd
  obtain ⟨c, hc⟩ := h
  exact ⟨(c : ZMod N), by rw [hc, Nat.cast_mul]⟩

private theorem residue_divInt (N : ℕ) (n d : ℤ) (hd : d ≠ 0)
    (hu : IsUnit (d : ZMod N)) :
    residue N (Rat.divInt n d) = (n : ZMod N) * (d : ZMod N)⁻¹ := by
  obtain ⟨c, hn, hc⟩ := Rat.num_den_mk hd (rfl : Rat.divInt n d = Rat.divInt n d)
  have hcast : (d : ZMod N) = (c : ZMod N) * ((Rat.divInt n d).den : ZMod N) := by
    simpa only [Int.cast_mul, Int.cast_natCast] using congrArg (fun z : ℤ => (z : ZMod N)) hc
  have hden : IsUnit ((Rat.divInt n d).den : ZMod N) := by
    apply isUnit_of_dvd_unit _ hu
    exact ⟨(c : ZMod N), by rw [hcast, mul_comm]⟩
  have hncast : (n : ZMod N) = (c : ZMod N) * ((Rat.divInt n d).num : ZMod N) := by
    simpa only [Int.cast_mul] using congrArg (fun z : ℤ => (z : ZMod N)) hn
  apply hu.mul_right_cancel
  dsimp only [residue]
  calc
    ((Rat.divInt n d).num : ZMod N) * ((Rat.divInt n d).den : ZMod N)⁻¹ *
        (d : ZMod N) = (n : ZMod N) := by
      rw [hcast]
      linear_combination -hncast +
        (c : ZMod N) * ((Rat.divInt n d).num : ZMod N) *
          (ZMod.mul_inv_of_unit _ hden)
    _ = (n : ZMod N) * (d : ZMod N)⁻¹ * (d : ZMod N) := by
      rw [mul_assoc, mul_comm ((d : ZMod N)⁻¹), ZMod.mul_inv_of_unit _ hu, mul_one]

private theorem residue_add (N : ℕ) (q r : ℚ)
    (hq : IsUnit (q.den : ZMod N)) (hr : IsUnit (r.den : ZMod N)) :
    residue N (q + r) = residue N q + residue N r := by
  rw [Rat.add_num_den q r,
    residue_divInt N _ _ (by exact_mod_cast mul_ne_zero q.den_nz r.den_nz)
      (by simpa only [Int.cast_mul, Int.cast_natCast] using hq.mul hr)]
  dsimp only [residue]
  push_cast
  have hinv : ((q.den : ZMod N) * (r.den : ZMod N))⁻¹ =
      (q.den : ZMod N)⁻¹ * (r.den : ZMod N)⁻¹ := by
    apply ZMod.inv_eq_of_mul_eq_one
    rw [mul_mul_mul_comm, ZMod.mul_inv_of_unit _ hq,
      ZMod.mul_inv_of_unit _ hr, one_mul]
  rw [hinv]
  linear_combination
    (q.num : ZMod N) * (q.den : ZMod N)⁻¹ * (ZMod.mul_inv_of_unit _ hr) +
    (r.num : ZMod N) * (r.den : ZMod N)⁻¹ * (ZMod.mul_inv_of_unit _ hq)

private theorem residue_sum (N : ℕ) (t : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ k ∈ t, IsUnit ((f k).den : ZMod N)) :
    IsUnit ((∑ k ∈ t, f k).den : ZMod N) ∧
      residue N (∑ k ∈ t, f k) = ∑ k ∈ t, residue N (f k) := by
  classical
  induction t using Finset.cons_induction_on with
  | empty => simp [residue]
  | cons k t hk ih =>
    have hfk := hf k (Finset.mem_cons_self k t)
    have hft : ∀ j ∈ t, IsUnit ((f j).den : ZMod N) :=
      fun j hj => hf j (Finset.mem_cons_of_mem hj)
    obtain ⟨hu, he⟩ := ih hft
    simp only [Finset.sum_cons]
    exact ⟨unit_den_of_dvd N _ _ (Rat.add_den_dvd _ _) (by
      simpa only [Nat.cast_mul] using hfk.mul hu), by rw [residue_add N _ _ hfk hu, he]⟩

private theorem residue_nat_div (N a d : ℕ) (hd : d ≠ 0)
    (hu : IsUnit (d : ZMod N)) :
    IsUnit (((a : ℚ) / d).den : ZMod N) ∧
      residue N ((a : ℚ) / d) = (a : ZMod N) * (d : ZMod N)⁻¹ := by
  have he : (a : ℚ) / d = Rat.divInt (a : ℤ) (d : ℤ) := by
    rw [Rat.divInt_eq_div, Int.cast_natCast, Int.cast_natCast]
  rw [he]
  constructor
  · apply unit_den_of_dvd N d _ _ hu
    exact_mod_cast Rat.den_dvd (a : ℤ) (d : ℤ)
  · simpa only [Int.cast_natCast] using
      residue_divInt N (a : ℤ) (d : ℤ) (by exact_mod_cast hd)
        (by simpa only [Int.cast_natCast] using hu)

private theorem numerator_zero_iff (N : ℕ) (q : ℚ)
    (hu : IsUnit (q.den : ZMod N)) :
    (q.num.natAbs : ZMod N) = 0 ↔ residue N q = 0 := by
  have hnum : (q.num.natAbs : ZMod N) = 0 ↔ (q.num : ZMod N) = 0 := by
    rw [ZMod.natCast_eq_zero_iff, ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natCast_dvd_natCast, Int.dvd_natAbs]
  rw [hnum]
  constructor
  · intro h
    simp [residue, h]
  · intro h
    have hmul := congrArg (fun x : ZMod N => x * q.den) h
    simpa only [residue, mul_assoc, mul_comm ((q.den : ZMod N)⁻¹),
      ZMod.mul_inv_of_unit _ hu, mul_one, zero_mul] using hmul

private theorem inverse_power (N : ℕ) (a : ZMod N) (ha : IsUnit a) (r : ℕ) :
    (a ^ r)⁻¹ = a⁻¹ ^ r := by
  apply ZMod.inv_eq_of_mul_eq_one
  rw [← mul_pow, ZMod.mul_inv_of_unit _ ha, one_pow]

private theorem unit_of_lt_prime (p : ℕ) (hp : p.Prime) (d k : ℕ)
    (hd : 0 < d) (hk : 0 < k) (hkp : k < p) : IsUnit (k : ZMod (p ^ d)) :=
  (ZMod.isUnit_natCast_iff_not_dvd_pow hp hd).2 (Nat.not_dvd_of_pos_of_lt hk hkp)

private theorem numerator_sum_iff (m p : ℕ) (hp : p.Prime) :
    (u m (p - 1) : ZMod (p ^ 4)) = 0 ↔
      (∑ k ∈ Finset.Icc 1 (p - 1),
        ((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
          ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2 *
            (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 1)) = 0 := by
  let f (k : ℕ) : ℚ := ((p - 1).choose k : ℚ) ^ 2 *
    ((p - 1 + k).choose k : ℚ) ^ 2 / k ^ (2 * m + 1)
  have hf (k : ℕ) (hk : k ∈ Finset.Icc 1 (p - 1)) :
      IsUnit ((f k).den : ZMod (p ^ 4)) ∧
        residue (p ^ 4) (f k) =
          ((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
            ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2 *
              (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 1) := by
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    have hu := unit_of_lt_prime p hp 4 k (by decide) (by omega) (by omega)
    have h := residue_nat_div (p ^ 4)
      ((p - 1).choose k ^ 2 * (p - 1 + k).choose k ^ 2) (k ^ (2 * m + 1))
      (pow_ne_zero _ (by omega)) (by simpa only [Nat.cast_pow] using hu.pow (2 * m + 1))
    simpa only [f, Nat.cast_mul, Nat.cast_pow, inverse_power _ _ hu] using h
  obtain ⟨hu, he⟩ := residue_sum (p ^ 4) (Finset.Icc 1 (p - 1)) f (fun k hk => (hf k hk).1)
  change ((∑ k ∈ Finset.Icc 1 (p - 1), f k).num.natAbs : ZMod (p ^ 4)) = 0 ↔ _
  rw [numerator_zero_iff _ _ hu, he]
  rw [Finset.sum_congr rfl fun k hk => (hf k hk).2]

private theorem binomial_square_expansion (p : ℕ) (hp : p.Prime) (k : ℕ)
    (hk : 1 ≤ k) (hkp : k < p) :
    ((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
        ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2 =
      (p : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4))⁻¹ ^ 2 -
        2 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4))⁻¹ ^ 3 := by
  have hp4 : (p : ZMod (p ^ 4)) ^ 4 = 0 := by rw [← Nat.cast_pow]; simp
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain _ | k := k
    · omega
    by_cases hk0 : k = 0
    · subst k
      have hp1 : 1 ≤ p := hp.one_le
      simp only [Nat.zero_add, Nat.sub_add_cancel hp1, Nat.choose_one_right,
        Nat.cast_sub hp1, Nat.cast_one, ZMod.inv_one, one_pow, mul_one]
      linear_combination hp4
    · have hkpos : 1 ≤ k := by omega
      have hprev := ih k (by omega) hkpos (by omega)
      have hu := unit_of_lt_prime p hp 4 k (by decide) (by omega) (by omega)
      have hus := unit_of_lt_prime p hp 4 (k + 1) (by decide) (by omega) hkp
      have hsub : k ≤ p - 1 := by omega
      have hc1 : ((p - 1).choose (k + 1) : ZMod (p ^ 4)) * (k + 1 : ℕ) =
          ((p - 1).choose k : ZMod (p ^ 4)) * ((p : ZMod (p ^ 4)) - 1 - k) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 4)))
          (Nat.choose_succ_right_eq (p - 1) k)
        simpa only [Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_sub hp.one_le,
          Nat.cast_one] using h
      have hc2 : ((p - 1 + (k + 1)).choose (k + 1) : ZMod (p ^ 4)) * (k + 1 : ℕ) =
          ((p - 1 + k).choose k : ZMod (p ^ 4)) * (p + k : ℕ) := by
        have h := congrArg (fun n : ℕ => (n : ZMod (p ^ 4)))
          (Nat.add_one_mul_choose_eq (p - 1 + k) k)
        have he : p - 1 + k + 1 = p + k := by omega
        simpa only [he, ← Nat.add_assoc, Nat.cast_mul, mul_comm] using h.symm
      have hrec :
          (((p - 1).choose (k + 1) : ZMod (p ^ 4)) ^ 2 *
            ((p - 1 + (k + 1)).choose (k + 1) : ZMod (p ^ 4)) ^ 2) *
              (k + 1 : ℕ) ^ 4 =
          (((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
            ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2) *
              ((p : ZMod (p ^ 4)) - 1 - k) ^ 2 * (p + k : ℕ) ^ 2 := by
        calc
          _ = ((((p - 1).choose (k + 1) : ZMod (p ^ 4)) * (k + 1 : ℕ)) *
              (((p - 1 + (k + 1)).choose (k + 1) : ZMod (p ^ 4)) * (k + 1 : ℕ))) ^ 2 := by ring
          _ = _ := by rw [hc1, hc2]; ring
      apply (hus.pow 4).mul_right_cancel
      rw [hrec, hprev]
      have hu1 := ZMod.mul_inv_of_unit _ hu
      have hus1 := ZMod.mul_inv_of_unit _ hus
      have hreduce :
          ((p : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4))⁻¹ ^ 2 -
            2 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4))⁻¹ ^ 3) *
              (p + k : ℕ) ^ 2 = (p : ZMod (p ^ 4)) ^ 2 := by
        simp only [Nat.cast_add]
        linear_combination
          ((p : ZMod (p ^ 4)) ^ 2 * ((k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹ + 1) -
            2 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹ ^ 2) * hu1 +
          ((k : ZMod (p ^ 4))⁻¹ ^ 2 - 4 * (k : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹ ^ 3 -
            2 * (p : ZMod (p ^ 4)) * (k : ZMod (p ^ 4))⁻¹ ^ 3) * hp4
      rw [mul_right_comm, hreduce]
      calc
        _ = (p : ZMod (p ^ 4)) ^ 2 * (k + 1 : ℕ) ^ 2 -
            2 * (p : ZMod (p ^ 4)) ^ 3 * (k + 1 : ℕ) := by
          simp only [Nat.cast_add, Nat.cast_one]
          linear_combination hp4
        _ = _ := by
          have hpow2 := congrArg (fun z : ZMod (p ^ 4) => z ^ 2) hus1
          have hpow3 := congrArg (fun z : ZMod (p ^ 4) => z ^ 3) hus1
          linear_combination
            -(p : ZMod (p ^ 4)) ^ 2 * (k + 1 : ℕ) ^ 2 * hpow2 +
              2 * (p : ZMod (p ^ 4)) ^ 3 * (k + 1 : ℕ) * hpow3

private theorem reflected_inverse_powers (N : ℕ) (x y : ZMod N)
    (hx : x ^ 4 = 0) (hy : IsUnit y) (hz : IsUnit (x - y)) (r : ℕ) :
    x ^ 2 * (x - y)⁻¹ ^ r =
        (-1) ^ r * (x ^ 2 * y⁻¹ ^ r + (r : ZMod N) * x ^ 3 * y⁻¹ ^ (r + 1)) ∧
      x ^ 3 * (x - y)⁻¹ ^ r = (-1) ^ r * x ^ 3 * y⁻¹ ^ r := by
  have hy1 := ZMod.mul_inv_of_unit _ hy
  have hz1 := ZMod.mul_inv_of_unit _ hz
  have hb2 : x ^ 2 * (x - y)⁻¹ + x ^ 2 * y⁻¹ + x ^ 3 * y⁻¹ ^ 2 = 0 := by
    apply hz.mul_left_cancel
    linear_combination x ^ 2 * hz1 - (x ^ 2 + x ^ 3 * y⁻¹) * hy1 + y⁻¹ ^ 2 * hx
  have hb3 : x ^ 3 * (x - y)⁻¹ + x ^ 3 * y⁻¹ = 0 := by
    apply hz.mul_left_cancel
    linear_combination x ^ 3 * hz1 - x ^ 3 * hy1 + y⁻¹ * hx
  induction r with
  | zero => simp
  | succ r ih =>
    constructor
    · simp only [pow_succ, Nat.cast_add, Nat.cast_one]
      linear_combination
        (x - y)⁻¹ * ih.1 + (-1) ^ r * y⁻¹ ^ r * hb2 +
          (-1) ^ r * (r : ZMod N) * y⁻¹ ^ (r + 1) * hb3
    · simp only [pow_succ]
      linear_combination (x - y)⁻¹ * ih.2 + (-1) ^ r * y⁻¹ ^ r * hb3

private theorem odd_harmonic_pair (m p : ℕ) (hp : p.Prime) :
    2 * (p : ZMod (p ^ 4)) ^ 2 *
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 3)) =
      -(2 * m + 3 : ℕ) * (p : ZMod (p ^ 4)) ^ 3 *
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 4)) := by
  have href :
      (∑ k ∈ Finset.Icc 1 (p - 1), ((p - k : ℕ) : ZMod (p ^ 4))⁻¹ ^ (2 * m + 3)) =
        ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 3) := by
    refine Finset.sum_bij (fun k _ => p - k) ?_ ?_ ?_ ?_
    · intro k hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro k hk l hl he
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hl1, hlp⟩ := Finset.mem_Icc.mp hl
      omega
    · intro k hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      exact ⟨p - k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rfl
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (p - 1)) :
      (p : ZMod (p ^ 4)) ^ 2 * ((p - k : ℕ) : ZMod (p ^ 4))⁻¹ ^ (2 * m + 3) =
        -((p : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 3)) -
          (2 * m + 3 : ℕ) * (p : ZMod (p ^ 4)) ^ 3 *
            (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 4) := by
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    have hu := unit_of_lt_prime p hp 4 k (by decide) (by omega) (by omega)
    have huz := unit_of_lt_prime p hp 4 (p - k) (by decide) (by omega) (by omega)
    have h := (reflected_inverse_powers (p ^ 4) p k (by rw [← Nat.cast_pow]; simp) hu
      (by simpa only [Nat.cast_sub (by omega : k ≤ p)] using huz) (2 * m + 3)).1
    have hsign : (-1 : ZMod (p ^ 4)) ^ (2 * m + 3) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hsign, neg_one_mul] at h
    simpa only [Nat.cast_sub (by omega : k ≤ p),
      (by omega : 2 * m + 3 + 1 = 2 * m + 4), neg_add, sub_eq_add_neg] using h
  have hsum := Finset.sum_congr rfl hterm
  rw [← Finset.mul_sum, href, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linear_combination hsum

private theorem twice_binomial_sum (m p : ℕ) (hp : p.Prime) :
    2 * (∑ k ∈ Finset.Icc 1 (p - 1),
        ((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
          ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2 *
            (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 1)) =
      -(2 * m + 7 : ℕ) * (p : ZMod (p ^ 4)) ^ 3 *
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 4)) := by
  have hterm (k : ℕ) (hk : k ∈ Finset.Icc 1 (p - 1)) :
      ((p - 1).choose k : ZMod (p ^ 4)) ^ 2 *
          ((p - 1 + k).choose k : ZMod (p ^ 4)) ^ 2 *
            (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 1) =
        (p : ZMod (p ^ 4)) ^ 2 * (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 3) -
          2 * (p : ZMod (p ^ 4)) ^ 3 * (k : ZMod (p ^ 4))⁻¹ ^ (2 * m + 4) := by
    obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
    rw [binomial_square_expansion p hp k hk1 (by omega)]
    simp only [sub_mul, mul_assoc, ← pow_add,
      (by omega : 2 + (2 * m + 1) = 2 * m + 3),
      (by omega : 3 + (2 * m + 1) = 2 * m + 4)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  have h := odd_harmonic_pair m p hp
  push_cast at h ⊢
  linear_combination h

private theorem finite_inverse_sum (p r : ℕ) (hp : p.Prime) :
    (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ r) =
      if (p - 1) ∣ r then -1 else 0 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have hsum : (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ r) =
      ∑ u : (ZMod p)ˣ, (u : ZMod p)⁻¹ ^ r := by
    refine Finset.sum_bij (fun k hk =>
      Units.mk0 (k : ZMod p) (by
        rw [ne_eq, ZMod.natCast_eq_zero_iff]
        obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
        exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))) ?_ ?_ ?_ ?_
    · intro k hk
      exact Finset.mem_univ _
    · intro k hk l hl he
      have he' := congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) he
      have hkl := (ZMod.natCast_eq_natCast_iff' k l p).mp he'
      obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
      obtain ⟨hl1, hlp⟩ := Finset.mem_Icc.mp hl
      simpa only [Nat.mod_eq_of_lt (by omega : k < p),
        Nat.mod_eq_of_lt (by omega : l < p)] using hkl
    · intro u hu
      have hnonzero : (u : ZMod p).val ≠ 0 := by
        intro h
        have hval := ZMod.natCast_zmod_val (u : ZMod p)
        rw [h, Nat.cast_zero] at hval
        exact u.ne_zero hval.symm
      refine ⟨(u : ZMod p).val,
        Finset.mem_Icc.mpr ⟨by omega, by have := ZMod.val_lt (u : ZMod p); omega⟩, ?_⟩
      apply Units.ext
      exact ZMod.natCast_zmod_val (u : ZMod p)
    · intro k hk
      rfl
  rw [hsum]
  have hperm := Equiv.sum_comp (Equiv.inv ((ZMod p)ˣ)) (fun u : (ZMod p)ˣ => (u : ZMod p) ^ r)
  calc
    _ = ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ r := by
      simpa only [Equiv.inv_apply, Units.val_inv_eq_inv_val] using hperm
    _ = _ := by
      simpa only [Units.val_pow_eq_pow_val, ZMod.card] using FiniteField.sum_pow_units (ZMod p) r

private theorem scale_cube_zero_iff (p : ℕ) (hp : p ≠ 0) (a : ZMod (p ^ 4)) :
    (p : ZMod (p ^ 4)) ^ 3 * a = 0 ↔
      ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p) a = 0 := by
  obtain ⟨n, rfl⟩ := ZMod.intCast_surjective a
  have hl : (p : ZMod (p ^ 4)) ^ 3 * (n : ZMod (p ^ 4)) =
      (((p : ℤ) ^ 3 * n : ℤ) : ZMod (p ^ 4)) := by norm_cast
  rw [hl, map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd,
    ZMod.intCast_zmod_eq_zero_iff_dvd, Int.natCast_pow,
    show (p : ℤ) ^ 4 = (p : ℤ) ^ 3 * p by ring]
  exact mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hp))

private theorem reduce_inverse_sum (p r : ℕ) (hp : p.Prime) :
    ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p)
        (∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod (p ^ 4))⁻¹ ^ r) =
      ∑ k ∈ Finset.Icc 1 (p - 1), (k : ZMod p)⁻¹ ^ r := by
  simp only [map_sum, map_pow]
  refine Finset.sum_congr rfl fun k hk => ?_
  congr 1
  apply Eq.symm
  apply ZMod.inv_eq_of_mul_eq_one
  obtain ⟨hk1, hkp⟩ := Finset.mem_Icc.mp hk
  have hu := unit_of_lt_prime p hp 4 k (by decide) (by omega) (by omega)
  simpa only [map_mul, map_natCast, map_one] using
    congrArg (ZMod.castHom (dvd_pow_self p (by decide : 4 ≠ 0)) (ZMod p))
      (ZMod.mul_inv_of_unit _ hu)

/--
Claimed to hold (unrefereed): Both congruence targets hold. The pinned upstream key congruence and
sufficiency
proof were replayed, and necessity plus the exact iff were kernel-checked against verbatim
repository definitions in Lean 4.36, with only the standard axioms. The statement is separately
compiled with repository Lean 4.35; no proof is imported. This target is claimed to hold
(unrefereed): The exact iff,
including necessity, was kernel-checked from the upstream key congruence over the verbatim
repository definitions (Lean 4.36, standard axioms only). Source: O. Kutal, A357513_conjecture,
Proof.lean at 59c677df3563c4c506dfafcdf45237475140bb86,
https://github.com/TheSil/A357513_conjecture/blob/59c677df3563c4c506dfafcdf45237475140bb86/Proof.lean.
Moved from `OpenConjectures/NumberTheory/OeisA357513`.
-/
public theorem general_supercongruence_holds : general_supercongruence
    := by
  intro m p hp
  by_cases hp2 : p = 2
  · subst p
    have hodd : ¬ 2 ∣ 2 * m + 7 := by omega
    norm_num [u, hodd]
    decide
  · have hp3 : 2 < p := Nat.two_lt_of_ne hp.ne_zero hp.ne_one hp2
    have hu2 : IsUnit (2 : ZMod (p ^ 4)) :=
      unit_of_lt_prime p hp 4 2 (by decide) (by decide) hp3
    have hz (a : ZMod (p ^ 4)) : 2 * a = 0 ↔ a = 0 := by
      constructor
      · intro h
        exact hu2.mul_left_cancel (by simpa only [mul_zero] using h)
      · intro h
        rw [h, mul_zero]
    rw [numerator_sum_iff m p hp, ← hz, twice_binomial_sum m p hp]
    simp only [neg_mul, neg_eq_zero]
    rw [mul_comm ((2 * m + 7 : ℕ) : ZMod (p ^ 4)) ((p : ZMod (p ^ 4)) ^ 3),
      mul_assoc, scale_cube_zero_iff p hp.ne_zero]
    simp only [map_mul, map_natCast, reduce_inverse_sum p _ hp, finite_inverse_sum p _ hp]
    by_cases he : (p - 1) ∣ 2 * m + 4
    · rw [ite_eq_left he, mul_neg_one, neg_eq_zero, ZMod.natCast_eq_zero_iff]
      simp only [he, true_and, not_not]
    · simp [he]

end MathlibExt.NumberTheory.OeisA357513Wanted
