/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.NumberTheory.AKS.Ref
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Size bounds for the AKS program

The AKS program runs every macro with one bit-length budget `bitBudget n`, polynomial in
`Nat.size n`. This file proves that every operand and loop count of the program fits that
budget.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg.AKSModel

open Cslib.Algorithms.Lean.AKS.Ref

/-- **The bit-length budget of the AKS program.** -/
def bitBudget (n : ℕ) : ℕ := 64 * (Nat.size n + 1) ^ 10

section

variable {n r : ℕ}

theorem size_le_bitBudget (n : ℕ) : Nat.size n ^ 5 + 4 ≤ bitBudget n := by
  unfold bitBudget
  have h1 : Nat.size n ^ 5 ≤ (Nat.size n + 1) ^ 10 :=
    (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 1 ≤ (Nat.size n + 1) ^ 10 := Nat.one_le_pow _ _ (by omega)
  omega

theorem size_le_bitBudget' (n : ℕ) : Nat.size n ≤ bitBudget n := by
  have := size_le_bitBudget n
  have : Nat.size n ≤ Nat.size n ^ 5 := by
    rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
    · simp [h]
    · exact Nat.le_self_pow (by omega) _
  omega

theorem sq_size_le_bitBudget (n : ℕ) : Nat.size n ^ 2 ≤ bitBudget n := by
  have := size_le_bitBudget n
  have : Nat.size n ^ 2 ≤ Nat.size n ^ 5 := by
    rcases Nat.eq_zero_or_pos (Nat.size n) with h | h
    · simp [h]
    · exact Nat.pow_le_pow_right h (by omega)
  omega

theorem lt_two_pow_bitBudget (n : ℕ) : n < 2 ^ bitBudget n :=
  lt_of_lt_of_le (Nat.lt_size_self n) (Nat.pow_le_pow_right (by omega) (size_le_bitBudget' n))

theorem lt_two_pow_of_le_bitBudget {x : ℕ} (h : x ≤ bitBudget n) : x < 2 ^ bitBudget n :=
  lt_of_le_of_lt h Nat.lt_two_pow_self

theorem fuel_mul_lt (n : ℕ) : (Nat.size n ^ 5 + 2 + 2) * n < 2 ^ bitBudget n := by
  have h1 : Nat.size n ^ 5 + 2 + 2 < 2 ^ (Nat.size n ^ 5 + 4) := Nat.lt_two_pow_self
  have h2 : n < 2 ^ Nat.size n := Nat.lt_size_self n
  calc (Nat.size n ^ 5 + 2 + 2) * n < 2 ^ (Nat.size n ^ 5 + 4) * 2 ^ Nat.size n :=
        Nat.mul_lt_mul'' h1 h2
    _ = 2 ^ (Nat.size n ^ 5 + 4 + Nat.size n) := (pow_add _ _ _).symm
    _ ≤ 2 ^ bitBudget n := Nat.pow_le_pow_right (by omega) (by
        unfold bitBudget
        have h1 : Nat.size n ^ 5 ≤ (Nat.size n + 1) ^ 10 :=
          (Nat.pow_le_pow_left (by omega) 5).trans (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : Nat.size n + 1 ≤ (Nat.size n + 1) ^ 10 := Nat.le_self_pow (by omega) _
        omega)

/-- **The packed width times the modulus fits the budget.** -/
theorem width_mul_le (hr : r ≤ Nat.size n ^ 5 + 4) :
    2 * (width n r * r) + 2 ≤ bitBudget n := by
  unfold bitBudget width
  set N := Nat.size n
  have hsr : Nat.size r ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
  have hX : N ^ 5 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hX1 : N + 1 ≤ (N + 1) ^ 5 := Nat.le_self_pow (by omega) _
  have h10 : (N + 1) ^ 10 = (N + 1) ^ 5 * (N + 1) ^ 5 := by ring
  have hw : 2 * N + Nat.size r + 1 ≤ 6 * (N + 1) ^ 5 := by omega
  have hr' : r ≤ 5 * (N + 1) ^ 5 := by omega
  have := Nat.mul_le_mul hw hr'
  rw [h10]
  nlinarith

/-- **The packed square fits the budget.** With `pw = 2 ^ width n r`, `pw ^ r * pw ^ r` plus the
budget is below `2 ^ bitBudget n`. -/
theorem pr_sq_add_lt (hr : r ≤ Nat.size n ^ 5 + 4) :
    (2 ^ width n r) ^ r * (2 ^ width n r) ^ r + bitBudget n < 2 ^ bitBudget n := by
  have h := width_mul_le hr
  set M := bitBudget n
  have hM : 3 ≤ M := by
    unfold M bitBudget
    have := Nat.one_le_pow 10 (Nat.size n + 1) (by omega)
    omega
  have e : (2 ^ width n r) ^ r * (2 ^ width n r) ^ r = 2 ^ (2 * (width n r * r)) := by
    rw [← pow_mul, ← pow_add]
    ring_nf
  rw [e]
  have h1 : 2 ^ (2 * (width n r * r)) < 2 ^ (M - 1) :=
    Nat.pow_lt_pow_right (by omega) (by omega)
  have h2 : M ≤ 2 ^ (M - 1) := by
    have h3 : M - 1 < 2 ^ (M - 1) := Nat.lt_two_pow_self
    omega
  have h3 : 2 ^ M = 2 ^ (M - 1) + 2 ^ (M - 1) := by
    conv_lhs => rw [show M = (M - 1) + 1 by omega, pow_succ]
    ring
  calc 2 ^ (2 * (width n r * r)) + M < 2 ^ (M - 1) + 2 ^ (M - 1) := by
        exact Nat.add_lt_add_of_lt_of_le h1 h2
    _ = 2 ^ M := h3.symm

/-- **The width fits the budget.** -/
theorem width_le (hr2 : 1 ≤ r) (hr : r ≤ Nat.size n ^ 5 + 4) : width n r ≤ bitBudget n := by
  have := width_mul_le hr
  have : width n r ≤ width n r * r := Nat.le_mul_of_pos_right _ hr2
  omega

/-- **The congruence bound fits the budget.** -/
theorem sq_bound_le (hr : r ≤ Nat.size n ^ 5 + 4) : r * Nat.size n ^ 2 + 1 ≤ bitBudget n := by
  unfold bitBudget
  set N := Nat.size n
  have hX : N ^ 5 ≤ (N + 1) ^ 5 := Nat.pow_le_pow_left (by omega) 5
  have hX1 : 1 ≤ (N + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
  have h2 : N ^ 2 ≤ (N + 1) ^ 5 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h10 : (N + 1) ^ 10 = (N + 1) ^ 5 * (N + 1) ^ 5 := by ring
  have hr' : r ≤ 5 * (N + 1) ^ 5 := by omega
  have := Nat.mul_le_mul hr' h2
  rw [h10]
  nlinarith

end

end Cslib.Complexity.BinReg.AKSModel
