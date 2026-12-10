/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

/-!
# Consecutive powers of two and three

## References

* K. Conrad, *Orders of units in modular arithmetic*, §4.
-/

namespace Nat

private lemma large_two (k : ℕ) : (2 : ZMod 80)^(4+k) ∈ ({16,32,64,48} : Finset (ZMod 80)) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, pow_succ]; simp only [Finset.mem_insert, Finset.mem_singleton] at ih
    rcases ih with h | h | h | h <;> rw [h] <;> decide

private lemma three_res (n : ℕ) : (3 : ZMod 80)^n ∈ ({1,3,9,27} : Finset (ZMod 80)) := by
  induction n with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]; simp only [Finset.mem_insert, Finset.mem_singleton] at ih
    rcases ih with h | h | h | h <;> rw [h] <;> decide

/-- **Consecutive powers of two and three.** The powers $2^m$ and $3^n$ differ by one, for
nonnegative exponents, exactly at exponent pairs $(1,0),(1,1),(2,1),(3,2)$.

Source: K. Conrad, [*Orders of units in modular arithmetic*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf), §4, Theorem 4.1, p. 5. -/
public theorem consecutive_two_three_powers (m n : ℕ) :
    (2 ^ m = 3 ^ n + 1 ∨ 3 ^ n = 2 ^ m + 1) ↔
    (m, n) ∈ ({(1, 0), (1, 1), (2, 1), (3, 2)} : Finset (ℕ × ℕ)) := by
  constructor
  · intro H
    have hm : m < 4 := by
      by_contra! h
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
      have h2 := large_two k
      have h3 := three_res n
      have hz : (2 : ZMod 80)^(4+k) = 3^n+1 ∨ (3 : ZMod 80)^n = 2^(4+k)+1 := by
        rcases H with h | h
        · left; exact_mod_cast congrArg (fun v : ℕ => (v : ZMod 80)) h
        · right; exact_mod_cast congrArg (fun v : ℕ => (v : ZMod 80)) h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2 h3
      rcases h2 with h | h | h | h <;> rcases h3 with t | t | t | t <;> rw [h,t] at hz <;>
        revert hz <;> decide
    have hn : n < 3 := by
      by_contra! hn
      have H₂ : 2^m ≤ 2^3 := Nat.pow_le_pow_right (by decide) (by omega)
      have H₃ : 3^3 ≤ 3^n := Nat.pow_le_pow_right (by decide) hn
      omega
    interval_cases m <;> interval_cases n <;> revert H <;> decide
  · intro H
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at H
    rcases H with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide

end Nat
