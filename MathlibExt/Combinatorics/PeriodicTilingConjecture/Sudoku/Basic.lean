/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.TwoAdic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.RingTheory.Coprime.Lemmas
public import Mathlib.Tactic.LinearCombination

/-!
# Basic facts for the structure of Sudoku solutions

Auxiliary facts used in Section 9 of R. Greenfeld and T. Tao, *A counterexample to the periodic
tiling conjecture*, Ann. of Math. 200 (2024): arithmetic in `ℤ/2^sℤ`, column periodicity of a
function on the Sudoku board, and the invariance of sums over one period under translation.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Sudoku

/-! ### Arithmetic in `ℤ/2^sℤ` -/

section ZModTwoPow

variable {s : ℕ}

/-- `2^s = 0` in `ℤ/2^sℤ`. -/
theorem two_pow_eq_zero : (2 : ZMod (2 ^ s)) ^ s = 0 := by
  exact_mod_cast ZMod.natCast_self (2 ^ s)

/-- An integer vanishes in `ℤ/2^sℤ` if and only if `2^s` divides it. -/
theorem intCast_eq_zero_iff (z : ℤ) : (z : ZMod (2 ^ s)) = 0 ↔ (2 : ℤ) ^ s ∣ z := by
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rfl

/-- Two integers agree in `ℤ/2^sℤ` if and only if `2^s` divides their difference. -/
theorem intCast_eq_intCast_iff (a b : ℤ) : (a : ZMod (2 ^ s)) = b ↔ (2 : ℤ) ^ s ∣ b - a := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub]; push_cast; rfl

/-- An odd integer is a unit in `ℤ/2^sℤ`. -/
theorem isUnit_intCast_of_odd {z : ℤ} (hz : Odd z) : IsUnit (z : ZMod (2 ^ s)) := by
  obtain ⟨k, rfl⟩ := hz
  have h2 : IsCoprime (2 * k + 1) 2 := ⟨1, -k, by ring⟩
  obtain ⟨u, v, huv⟩ := IsCoprime.pow_right (n := s) h2
  refine IsUnit.of_mul_eq_one (u : ZMod (2 ^ s)) ?_
  have := congrArg (fun z : ℤ => (z : ZMod (2 ^ s))) huv
  push_cast at this
  rw [two_pow_eq_zero] at this
  push_cast
  linear_combination this

/-- Multiplication by an odd integer is injective on `ℤ/2^sℤ`. -/
theorem eq_zero_of_odd_mul {z : ℤ} (hz : Odd z) {x : ZMod (2 ^ s)}
    (h : (z : ZMod (2 ^ s)) * x = 0) : x = 0 :=
  (isUnit_intCast_of_odd hz).mul_right_eq_zero.mp h

/-- Multiplication by an odd integer is injective on `ℤ/2^sℤ`. -/
theorem eq_of_odd_mul {z : ℤ} (hz : Odd z) {x y : ZMod (2 ^ s)}
    (h : (z : ZMod (2 ^ s)) * x = z * y) : x = y :=
  sub_eq_zero.mp (eq_zero_of_odd_mul hz (by rw [mul_sub, h, sub_self]))

/-- Integers that agree in `ℤ/2^sℤ`, `s ≥ 1`, have the same parity. -/
theorem odd_iff_of_intCast_eq (hs : 1 ≤ s) {a b : ℤ} (h : (a : ZMod (2 ^ s)) = b) :
    Odd a ↔ Odd b := by
  rw [intCast_eq_intCast_iff] at h
  have h2 : (2 : ℤ) ∣ b - a := (dvd_pow_self 2 (by omega)).trans h
  constructor
  · intro ha
    have : b = a + (b - a) := by ring
    rw [this]; exact ha.add_even (even_iff_two_dvd.mpr h2)
  · intro hb
    have : a = b - (b - a) := by ring
    rw [this]; exact hb.sub_even (even_iff_two_dvd.mpr h2)

/-- An odd integer does not vanish in `ℤ/2^sℤ` for `s ≥ 1`. -/
theorem intCast_ne_zero_of_odd (hs : 1 ≤ s) {z : ℤ} (hz : Odd z) : (z : ZMod (2 ^ s)) ≠ 0 := by
  intro h
  have := (odd_iff_of_intCast_eq hs (h.trans (Int.cast_zero).symm)).mp hz
  exact absurd this (by decide)

/-- The residue of an odd integer in `ℤ/2^sℤ`, `s ≥ 1`, has odd canonical representative. -/
theorem odd_val_intCast (hs : 1 ≤ s) {z : ℤ} (hz : Odd z) : Odd (z : ZMod (2 ^ s)).val := by
  have h := ZMod.val_intCast (n := 2 ^ s) z
  have hcast : ((((z : ZMod (2 ^ s)).val : ℤ)) : ZMod (2 ^ s)) = z := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have := (odd_iff_of_intCast_eq hs hcast).mpr hz
  exact_mod_cast this

/-- Distinct natural numbers below `2^s` are distinct in `ℤ/2^sℤ`. -/
theorem natCast_inj_of_lt {a b : ℕ} (ha : a < 2 ^ s) (hb : b < 2 ^ s)
    (h : (a : ZMod (2 ^ s)) = b) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at h
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h

/-- The element `q/2 = 2^(s-1)` of `ℤ/2^sℤ`, where `q = 2^s`. -/
def half (s : ℕ) : ZMod (2 ^ s) := ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s))

/-- `q/2 ≠ 0` in `ℤ/qℤ` for `q = 2^s`, `s ≥ 1`. -/
theorem half_ne_zero (hs : 1 ≤ s) : half s ≠ 0 := by
  intro h
  have h' : ((2 ^ (s - 1) : ℕ) : ZMod (2 ^ s)) = ((0 : ℕ) : ZMod (2 ^ s)) := by
    rw [Nat.cast_zero]; exact h
  have := natCast_inj_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega)) (by positivity) h'
  exact absurd this (by positivity)

/-- `2 * (q/2) = 0` in `ℤ/qℤ`. -/
theorem two_mul_half (hs : 1 ≤ s) : 2 * half s = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have h := two_pow_eq_zero (s := k + 1)
  simp only [half, Nat.add_sub_cancel, Nat.cast_pow, Nat.cast_ofNat]
  rw [← h]; ring

/-- Every non-zero element of `ℤ/2^sℤ` has a multiple equal to `q/2`. -/
theorem exists_mul_eq_half (hs : 1 ≤ s) {x : ZMod (2 ^ s)} (hx : x ≠ 0) :
    ∃ t : ℕ, x * t = half s := by
  have hv : x.val ≠ 0 := by rwa [Ne, ZMod.val_eq_zero]
  obtain ⟨k, u, hu, hku⟩ := Nat.exists_eq_two_pow_mul_odd hv
  have hk : k < s := by
    have h1 : 2 ^ k ≤ x.val := by
      rw [hku]; exact Nat.le_mul_of_pos_right _ hu.pos
    have h2 := ZMod.val_lt x
    by_contra hks
    exact absurd (h1.trans_lt h2) (not_lt.mpr (Nat.pow_le_pow_right (by norm_num) (by omega)))
  have huo : Odd (u : ℤ) := by exact_mod_cast hu
  obtain ⟨w, hw⟩ := (isUnit_intCast_of_odd (s := s) huo).exists_right_inv
  refine ⟨w.val * 2 ^ (s - 1 - k), ?_⟩
  have hx' : x = ((2 ^ k * u : ℕ) : ZMod (2 ^ s)) := by rw [← hku, ZMod.natCast_zmod_val]
  rw [hx']
  simp only [half, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
  have hw' : (u : ZMod (2 ^ s)) * w = 1 := by exact_mod_cast hw
  have hpow : (2 : ZMod (2 ^ s)) ^ (s - 1) = 2 ^ k * 2 ^ (s - 1 - k) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]
  linear_combination (2 : ZMod (2 ^ s)) ^ k * 2 ^ (s - 1 - k) * hw'

end ZModTwoPow

/-! ### Periodic columns -/

section Periodic

variable {R : Type*}

/-- The columns `m ↦ F n m`, `1 ≤ n ≤ N`, of a function on the Sudoku board all have period
`P`. -/
def ColPeriodic (N P : ℕ) (F : ℕ → ℤ → R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ, F n (m + P) = F n m

/-- Columns with period `P` are invariant under shifts by multiples of `P`. -/
theorem ColPeriodic.add_mul {N P : ℕ} {F : ℕ → ℤ → R} (h : ColPeriodic N P F) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n ≤ N) (m k : ℤ) : F n (m + k * P) = F n m := by
  have hp : Function.Periodic (fun m => F n m) (P : ℤ) := fun m => h n h1 h2 m
  exact hp.int_mul k m

/-- A column with period `P` takes the same value at `m` and at `m % P`. -/
theorem ColPeriodic.emod {N P : ℕ} {F : ℕ → ℤ → R} (h : ColPeriodic N P F) {n : ℕ}
    (h1 : 1 ≤ n) (h2 : n ≤ N) (m : ℤ) : F n (m % P) = F n m := by
  have : m % (P : ℤ) = m + (-(m / P)) * P := by rw [Int.emod_def]; ring
  rw [this, h.add_mul h1 h2]

/-- Sums over one period are invariant under translation. -/
theorem sum_range_add_eq {P : ℕ} {g : ℤ → ℕ}
    (hg : ∀ m, g (m + P) = g m) (t : ℤ) :
    ∑ m ∈ Finset.range P, g (m + t) = ∑ m ∈ Finset.range P, g m := by
  have step : ∀ t : ℤ, ∑ m ∈ Finset.range P, g (m + (t + 1)) =
      ∑ m ∈ Finset.range P, g (m + t) := by
    intro t
    have h1 := Finset.sum_range_succ' (fun k : ℕ => g (k + t)) P
    rw [Finset.sum_range_succ] at h1
    have h2 : g ((P : ℕ) + t) = g ((0 : ℕ) + t) := by
      rw [add_comm, hg, Nat.cast_zero, zero_add]
    rw [h2] at h1
    have h3 := add_right_cancel h1
    rw [h3]
    refine Finset.sum_congr rfl fun m _ => ?_
    congr 1; push_cast; ring
  induction t using Int.induction_on with
  | zero => simp
  | succ i ih => rw [step, ih]
  | pred i ih =>
    rw [← ih, ← step (-(i : ℤ) - 1)]
    congr 1; funext m; congr 1; ring

end Periodic

/-! ### Values of Sudoku solutions -/

variable {s₀ N : ℕ}

/-- A Sudoku solution never takes the value `0` on the board. -/
theorem IsSudoku.ne_zero (hs : 1 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F)
    {n : ℕ} (h1 : 1 ≤ n) (h2 : n ≤ N) (m : ℤ) : F n m ≠ 0 := by
  obtain ⟨a, b, c, hc, h⟩ := hF m 0
  have := h n h1 h2
  simp only [zero_mul, zero_add] at this
  rw [this]
  exact fun h0 => fq_ne_zero hs _ ((isUnit_intCast_of_odd hc).mul_right_eq_zero.mp h0)

end MathlibExt.Combinatorics.PeriodicTiling.Sudoku
