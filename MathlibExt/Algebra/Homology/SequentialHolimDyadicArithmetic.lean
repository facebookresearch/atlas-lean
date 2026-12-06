/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.NatAbs
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Integer controls for the constant doubling tower

These are specific arithmetic clients of the existing signed difference
x_n - 2x_{n+1}. They do not define another tower product/difference engine.
The alternating sequence 0,1 yields a two-step recurrence. Its telescope
forces 3x_0+2 to be divisible by every 4^N, which is impossible in ℤ.
-/

@[expose] public section

set_option autoImplicit false
set_option warningAsError true

namespace SequentialHolimDyadicArithmetic

/-- An integer divisible by all powers of a natural base at least two is zero. -/
theorem eq_zero_of_all_power_dvd (a : ℕ) (ha : 2 ≤ a) (z : ℤ)
    (h : ∀ N : ℕ, (a : ℤ) ^ N ∣ z) : z = 0 := by
  by_contra hz
  have grow : ∀ N : ℕ, N < a ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [pow_succ]
      nlinarith
  let N := z.natAbs
  obtain ⟨k, hk⟩ := h N
  have hk0 : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact hz hk
  have hkpos : 0 < k.natAbs := Int.natAbs_pos.mpr hk0
  have habs : z.natAbs = a ^ N * k.natAbs := by
    rw [hk, Int.natAbs_mul, Int.natAbs_pow]
    simp
  have hbound : a ^ N ≤ z.natAbs := by
    rw [habs]
    have hm := Nat.mul_le_mul_left (a ^ N) (Nat.succ_le_of_lt hkpos)
    simpa only [Nat.mul_one] using hm
  have hg := grow N
  dsimp only [N] at hg
  omega

/-- The literal alternating integer sequence 0,1,0,1,... -/
def alternating (n : ℕ) : ℤ := if n % 2 = 0 then 0 else 1

@[simp]
theorem alternating_even (N : ℕ) : alternating (2 * N) = 0 := by
  simp [alternating, Nat.mul_mod]

@[simp]
theorem alternating_odd (N : ℕ) : alternating (2 * N + 1) = 1 := by
  simp [alternating, Nat.add_mod, Nat.mul_mod]

/-- A preimage of the alternating sequence has the actual two-step recurrence. -/
theorem alternating_two_step (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = alternating n) (N : ℕ) :
    x (2 * N) = 2 + 4 * x (2 * (N + 1)) := by
  have h₀ := h (2 * N)
  have h₁ := h (2 * N + 1)
  rw [alternating_even] at h₀
  rw [alternating_odd] at h₁
  have hi : 2 * N + 1 + 1 = 2 * (N + 1) := by omega
  rw [hi] at h₁
  omega

/-- The integer telescope, with an explicit endpoint at coordinate 2N. -/
theorem alternating_telescope (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = alternating n) (N : ℕ) :
    3 * x 0 + 2 = (4 : ℤ) ^ N * (3 * x (2 * N) + 2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [ih, alternating_two_step x h N, pow_succ]
    ring

/-- Every power of four divides the integer 3x_0+2 of a proposed preimage. -/
theorem alternating_all_four_powers_dvd (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = alternating n) :
    ∀ N : ℕ, (4 : ℤ) ^ N ∣ 3 * x 0 + 2 := by
  intro N
  exact ⟨3 * x (2 * N) + 2, alternating_telescope x h N⟩

/-- The alternating sequence is not in the image of the doubling-tower difference. -/
theorem alternating_has_no_preimage :
    ¬ ∃ x : ℕ → ℤ, ∀ n, x n - 2 * x (n + 1) = alternating n := by
  rintro ⟨x, hx⟩
  have hz : 3 * x 0 + 2 = 0 :=
    eq_zero_of_all_power_dvd 4 (by omega) (3 * x 0 + 2)
      (alternating_all_four_powers_dvd x hx)
  omega

/-- The homogeneous recurrence has an actual telescoping endpoint x_(m+N). -/
theorem homogeneous_telescope (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = 0) (m N : ℕ) :
    x m = (2 : ℤ) ^ N * x (m + N) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hs : x (m + N) = 2 * x (m + N + 1) := by have := h (m + N); omega
    rw [ih, hs, pow_succ, ← Nat.add_assoc]
    ring

/-- The actual difference kernel on integer sequences is zero. -/
theorem homogeneous_sequence_zero (x : ℕ → ℤ)
    (h : ∀ n, x n - 2 * x (n + 1) = 0) : x = 0 := by
  funext m
  apply eq_zero_of_all_power_dvd 2 (by omega) (x m)
  intro N
  exact ⟨x (m + N), homogeneous_telescope x h m N⟩

end SequentialHolimDyadicArithmetic
