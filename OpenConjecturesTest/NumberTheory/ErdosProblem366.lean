/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem366.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem366

theorem ErdosProblem366_prime_power_full (p e k : ℕ) (hp : p.Prime) (hk : k ≤ e) :
    Nat.IsKFull k (p ^ e) := by
  refine ⟨pow_ne_zero _ hp.ne_zero, ?_⟩
  intro q hq hqdvd
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow hqdvd)
  subst q
  exact pow_dvd_pow p hk

example : Nat.IsKFull 3 8 := ErdosProblem366_prime_power_full 2 3 3 Nat.prime_two (by decide)
example : Nat.IsKFull 2 9 := ErdosProblem366_prime_power_full 3 2 2 Nat.prime_three (by decide)
example : ¬ Nat.IsKFull 3 9 := by
  intro h
  have := h.2 3 Nat.prime_three (by decide)
  norm_num at this
example : ¬ Nat.IsKFull 2 0 := Nat.not_isKFull_zero 2

example (h : two_full_successor_three_full_exists) :
    ∃ a b : ℕ, 0 < a ∧ b = a + 1 ∧ Nat.IsKFull 2 a ∧ Nat.IsKFull 3 b := by
  rcases h with ⟨n, hn, h2, h3⟩
  exact ⟨n, n + 1, hn, rfl, h2, h3⟩
example (h : consecutive_three_full_numbers_exist) :
    ∃ a b : ℕ, 0 < a ∧ b = a + 1 ∧ Nat.IsKFull 3 a ∧ Nat.IsKFull 3 b := by
  rcases h with ⟨n, hn, h3, hnext⟩
  exact ⟨n, n + 1, hn, rfl, h3, hnext⟩
