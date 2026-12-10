/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimeIff
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# Tests for uniform distribution modulo a prime

These examples exercise both prime branches, a nontrivial multiplicative order, and the
necessity of discriminant divisibility and regularity.

## References

* Somer and Křížek, *Generalization of a Theorem of Vélez on
  Uniform Distribution in Second-Order Linear Recurrences*, INTEGERS
  25 (2025), Article A1, Theorem 2.3 (i).
-/

namespace MathlibExtTest.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimeIff

open MetaMathlibExt

private theorem weighted_recurrence (n : ℕ) :
    ((n + 2 : ℕ) : ℤ) * 2 ^ (n + 2) =
      4 * (((n + 1 : ℕ) : ℤ) * 2 ^ (n + 1)) + (-4) * ((n : ℤ) * 2 ^ n) := by
  simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, pow_add]
  ring

private theorem order_two_mod_five : orderOf (2 : ZMod 5) = 4 := by
  apply (orderOf_eq_iff (by norm_num : 0 < 4)).mpr
  refine ⟨by decide, ?_⟩
  intro m hm hm0
  interval_cases m <;> norm_num at hm0 ⊢ <;> decide

private theorem four_half_mod_five : (4 : ZMod 5) * (2 : ZMod 5)⁻¹ = 2 := by
  have h : (3 : ZMod 5) * 2 = 1 := by decide
  have h' : (4 : ZMod 5) * 3 = 2 := by decide
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  rw [inv_eq_of_mul_eq_one_left h, h']

example : IsUniformlyDistributedMod (fun n => (n : ℤ) * 2 ^ n) 5 ∧
    recurrenceRestrictedPeriodMod (fun n => (n : ℤ) * 2 ^ n) 5 = 5 ∧
      recurrencePeriodMod (fun n => (n : ℤ) * 2 ^ n) 5 / 5 = 4 := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have ht := uniformlyDistributedMod_prime_iff (a := 4) (b := -4)
    (w := fun n => (n : ℤ) * 2 ^ n) weighted_recurrence (p := 5) (by norm_num)
  have hu : IsUniformlyDistributedMod (fun n => (n : ℤ) * 2 ^ n) 5 :=
    ht.1.mpr ⟨by norm_num, by norm_num [IsRegularMod]⟩
  have hc := ht.2 hu
  refine ⟨hu, hc.1, ?_⟩
  simpa only [Int.cast_ofNat, four_half_mod_five, order_two_mod_five] using
    ((hc.2.1 (by norm_num)).2)

example : IsUniformlyDistributedMod (fun n => (n : ℤ)) 2 ∧
    recurrenceRestrictedPeriodMod (fun n => (n : ℤ)) 2 = 2 ∧
      recurrencePeriodMod (fun n => (n : ℤ)) 2 / 2 = 1 := by
  let : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  have hw (n : ℕ) : ((n + 2 : ℕ) : ℤ) = 2 * ((n + 1 : ℕ) : ℤ) + (-1) * (n : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
    ring
  have ht := uniformlyDistributedMod_prime_iff hw (p := 2) (by norm_num)
  have hu : IsUniformlyDistributedMod (fun n => (n : ℤ)) 2 :=
    ht.1.mpr ⟨by norm_num, by norm_num [IsRegularMod]⟩
  exact ⟨hu, (ht.2 hu).1, (ht.2 hu).2.2.1 rfl⟩

example : ¬ IsUniformlyDistributedMod (fun n => (2 : ℤ) ^ n) 5 := by
  let : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hw (n : ℕ) : (2 : ℤ) ^ (n + 2) = 4 * 2 ^ (n + 1) + (-4) * 2 ^ n := by
    simp only [pow_add]
    ring
  have ht := uniformlyDistributedMod_prime_iff hw (p := 5) (by norm_num)
  intro hu
  have hreg := (ht.1.mp hu).2
  norm_num [IsRegularMod] at hreg

example : IsRegularMod (fun n => (Nat.fib n : ℤ)) 3 ∧
    ¬ IsUniformlyDistributedMod (fun n => (Nat.fib n : ℤ)) 3 := by
  let : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  have hw (n : ℕ) : (Nat.fib (n + 2) : ℤ) =
      1 * (Nat.fib (n + 1) : ℤ) + 1 * (Nat.fib n : ℤ) := by
    simp [Nat.fib_add_two, add_comm]
  have ht := uniformlyDistributedMod_prime_iff (a := 1) (b := 1)
    (w := fun n => (Nat.fib n : ℤ)) hw (p := 3) (by norm_num)
  refine ⟨by norm_num [IsRegularMod, Nat.fib], ?_⟩
  intro hu
  have hD := (ht.1.mp hu).1
  norm_num at hD

end MathlibExtTest.NumberTheory.VelezUniformDistributionUniformlyDistributedModPrimeIff
