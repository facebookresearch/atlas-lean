/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.EngelExpansion
public import MathlibExt.NumberTheory.PierceExpansion
import Mathlib.Data.Int.ModEq

/-!
# Lower bounds on maximal Pierce and Engel expansion lengths

The finitary bounds of Theorem 1.5 are adapted from the Formal-Math repository's formalization of
O. Baraskar, P. Gokhale, S. Jain, and A. Kieżun, “Asymptotic Behavior of Iterated Sets of
Remainders” (2026), arXiv:2609.24412v1.
-/

open scoped Nat

namespace PierceExpansion

/-- The congruence anchor for reversing successive Pierce steps with quotients
`j + 1, j, …, 2`. -/
private def pierceAnchor : ℕ → ℤ
  | 0 => 1
  | j + 1 => 1 - ((j + 2 : ℕ) : ℤ) * pierceAnchor j

/-- A positive remainder below `n / (j + 2)` in the factorial congruence class can be
reached at step `j + 1` from a numerator in `[1, n]`. The first step reaches the
positive starting remainder below `n / 2`. -/
private theorem exists_traj_of_interval_congruence {n j r : ℕ} (hr : 0 < r)
    (hupper : r * (j + 2) < n)
    (hcong : (r : ℤ) ≡ pierceAnchor j * n [ZMOD ((j + 1)! : ℕ)]) :
    ∃ a ∈ Finset.Icc 1 n, traj n a (j + 1) = r ∧ ∀ i ≤ j + 1, traj n a i ≠ 0 := by
  induction j generalizing r with
  | zero =>
    change r * 2 < n at hupper
    have ha : 0 < n - r := by omega
    have hstep : traj n (n - r) 1 = r := by
      rw [traj_one ha.ne', Nat.mod_eq_sub_mod (Nat.sub_le n r),
        Nat.sub_sub_self (show r ≤ n by omega), Nat.mod_eq_of_lt (show r < n - r by omega)]
    refine ⟨n - r, Finset.mem_Icc.mpr ⟨ha, Nat.sub_le _ _⟩, hstep, fun i hi => ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hi with rfl | rfl
    · simpa only [traj_zero] using ha.ne'
    · simpa only [hstep] using hr.ne'
  | succ j ih =>
    let q := j + 2
    let m := (j + 1)!
    have hq : (q : ℤ) ≠ 0 := by change ((j + 2 : ℕ) : ℤ) ≠ 0; omega
    have hqr : r * q + r < n := by simpa [q, Nat.mul_succ] using hupper
    have hrn : r ≤ n := by omega
    have hscaled : (r : ℤ) ≡ n - q * (pierceAnchor j * n) [ZMOD (q : ℤ) * m] := by
      simpa only [q, m, pierceAnchor, Nat.factorial_succ (j + 1), Int.natCast_mul,
        Int.sub_mul, one_mul, mul_assoc] using hcong
    have hdiff : (n : ℤ) - r ≡ (q : ℤ) * (pierceAnchor j * n) [ZMOD (q : ℤ) * m] := by
      simpa only [sub_sub_cancel] using hscaled.sub_left (n : ℤ)
    have hdiv : q ∣ n - r := by
      have hmod := hdiff.of_mul_right (m : ℤ)
      have hdvd := hmod.dvd_iff.mpr (dvd_mul_right _ _)
      exact Int.ofNat_dvd.mp (by simpa only [Int.natCast_sub hrn] using hdvd)
    let p := (n - r) / q
    have hp : p * q = n - r := Nat.div_mul_cancel hdiv
    have hqpos : 0 < q := Nat.succ_pos _
    have hrp : r < p := (Nat.mul_lt_mul_right hqpos).mp (by omega)
    have hpcong : (p : ℤ) ≡ pierceAnchor j * n [ZMOD (m : ℤ)] := by
      apply Int.ModEq.mul_left_cancel' hq
      have hpz : (p : ℤ) * q = (n : ℤ) - r := by exact_mod_cast hp
      rwa [mul_comm (q : ℤ) (p : ℤ), hpz]
    obtain ⟨a, ha, haj, halive⟩ := ih (r := p) (hr.trans hrp)
      (show p * (j + 2) < n by change p * q < n; omega) hpcong
    have hmod : n % p = r := by
      have hn : n = r + p * q := by omega
      rw [hn, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrp]
    have hlast : traj n a (j + 1 + 1) = r := by
      rw [traj_succ_of_ne_zero (halive (j + 1) le_rfl), haj, hmod]
    refine ⟨a, ha, hlast, fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact halive i (Nat.le_of_lt_succ h)
    · simpa only [hlast] using hr.ne'

/-- A factorial-sized denominator leaves room for the required congruence class in the
open Pierce interval. -/
private theorem exists_interval_congruence_of_factorial_lt {n j : ℕ} (hfact : (j + 3)! < n) :
    ∃ r, 0 < r ∧ r * (j + 2) < n ∧
      (r : ℤ) ≡ pierceAnchor j * n [ZMOD ((j + 1)! : ℕ)] := by
  let m := (j + 1)!
  let b := n / (j + 3) + 1
  let d : ℤ := (pierceAnchor j * n - b) % m
  have hm : 0 < (m : ℤ) := by exact_mod_cast Nat.factorial_pos (j + 1)
  have hd₀ : 0 ≤ d := Int.emod_nonneg _ hm.ne'
  have hd₁ : d < m := Int.emod_lt_of_pos _ hm
  have hcast : (d.toNat : ℤ) = d := Int.toNat_of_nonneg hd₀
  have hd : d.toNat < m := by exact_mod_cast (hcast ▸ hd₁)
  have hfact' : m * (j + 2) * (j + 3) < n := by
    have heq : (j + 3)! = m * (j + 2) * (j + 3) := by
      rw [Nat.factorial_succ (j + 2), Nat.factorial_succ (j + 1)]
      dsimp [m]
      ac_rfl
    rwa [← heq]
  have hbound : (b + d.toNat) * (j + 2) ≤ (n / (j + 3) + m) * (j + 2) := by
    apply Nat.mul_le_mul_right
    dsimp [b]
    omega
  have hdiv := Nat.mul_le_mul_right (j + 2) (Nat.div_mul_le_self n (j + 3))
  have hprod : (n / (j + 3) + m) * (j + 2) * (j + 3) < n * (j + 3) := by
    calc
      _ = n / (j + 3) * (j + 3) * (j + 2) + m * (j + 2) * (j + 3) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_right_comm (n / (j + 3))]
      _ < n * (j + 2) + n := Nat.add_lt_add_of_le_of_lt hdiv hfact'
      _ = n * (j + 3) := (Nat.mul_succ _ _).symm
  refine ⟨b + d.toNat, (Nat.succ_pos _).trans_le (Nat.le_add_right b _),
    hbound.trans_lt ((Nat.mul_lt_mul_right (Nat.succ_pos (j + 2))).mp hprod), ?_⟩
  simpa only [Int.natCast_add, hcast, add_sub_cancel] using
    (Int.mod_modEq (pierceAnchor j * n - b) (m : ℤ)).add_left (b : ℤ)

/-- For `n ≥ 121`, the maximal Pierce expansion length of a fraction with denominator
`n` is at least one less than the largest natural number whose factorial is below `n`. -/
public theorem findGreatest_factorial_sub_one_le_maxLength (n : ℕ) (hn : 121 ≤ n) :
    Nat.findGreatest (fun k => k ! < n) n - 1 ≤ maxLength n := by
  let k := Nat.findGreatest (fun k => k ! < n) n
  have hfive : 5! < n := by exact hn
  have hfive_le : 5 ≤ n := (show 5 ≤ 121 by decide).trans hn
  have hk : 5 ≤ k := Nat.le_findGreatest (P := fun t => t ! < n) hfive_le hfive
  have hfact : k ! < n := Nat.findGreatest_spec (P := fun t => t ! < n) hfive_le hfive
  let j := k - 3
  have hj : j + 3 = k := by dsimp [j]; omega
  obtain ⟨r, hr, hupper, hcong⟩ :=
    exists_interval_congruence_of_factorial_lt (show (j + 3)! < n by rwa [hj])
  obtain ⟨a, ha, _, halive⟩ := exists_traj_of_interval_congruence hr hupper hcong
  have hlen : j + 1 < length n a :=
    lt_of_not_ge fun h => halive _ h (traj_length_eq_zero n a)
  exact (show k - 1 ≤ length n a by omega).trans (length_le_maxLength ha)

end PierceExpansion

namespace EngelExpansion

/-- Following the quotient-two branch of the Engel steps doubles the difference from
`n` at each step, while the trajectory stays above `n / 2`. -/
private theorem traj_sub_one_eq_sub_pow_two {n j : ℕ} (h : 2 ^ (j + 1) < n) :
    traj n (n - 1) j = n - 2 ^ j := by
  induction j with
  | zero => simp [traj_zero]
  | succ j ih =>
    rw [pow_succ] at h
    have hpos : 0 < (2 : ℕ) ^ (j + 1) := Nat.pow_pos (by decide)
    have hprev : 2 ^ (j + 1) < n := by omega
    have hdouble : (2 : ℕ) ^ (j + 1) = 2 * 2 ^ j := by rw [pow_succ, mul_comm]
    have hp : 0 < (2 : ℕ) ^ j := Nat.pow_pos (by decide)
    have hnonzero : n - 2 ^ j ≠ 0 := by omega
    rw [traj_succ_of_ne_zero (ih hprev ▸ hnonzero), ih hprev]
    apply (negRem_eq_iff hnonzero).mpr
    exact ⟨by omega, ⟨2, by omega⟩⟩

/-- For `n ≥ 9`, the maximal Engel expansion length of a fraction with denominator
`n` is at least the floor of the base-two logarithm of `n - 1`. -/
public theorem log2_sub_one_le_maxLength (n : ℕ) (hn : 9 ≤ n) :
    Nat.log2 (n - 1) ≤ maxLength n := by
  let m := Nat.log2 (n - 1)
  have h₈ : 8 ≤ n - 1 := Nat.le_sub_of_add_le hn
  have hn₀ : n - 1 ≠ 0 := by omega
  have hm : 3 ≤ m := (Nat.le_log2 hn₀).mpr h₈
  have hpow : 2 ^ m ≤ n - 1 := Nat.log2_self_le hn₀
  let j := m - 1
  have hj : j + 1 = m := by dsimp [j]; omega
  have hlive : ∀ i ≤ j, traj n (n - 1) i ≠ 0 := by
    intro i hi
    have hipow : 2 ^ (i + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) (by omega)
    have hsmall : 2 ^ i ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    rw [traj_sub_one_eq_sub_pow_two (show 2 ^ (i + 1) < n by omega)]
    omega
  have hlen : j < length n (n - 1) :=
    lt_of_not_ge fun h => hlive _ h (traj_length_eq_zero n (n - 1))
  exact (show m ≤ length n (n - 1) by omega).trans (length_le_maxLength (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))

end EngelExpansion
