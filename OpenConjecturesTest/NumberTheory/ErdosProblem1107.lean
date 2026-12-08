/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem1107.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem1107

theorem ErdosProblem1107_prime_power_full (p e k : ℕ) (hp : p.Prime) (hk : k ≤ e) :
    Nat.IsKFull k (p ^ e) := by
  refine ⟨pow_ne_zero _ hp.ne_zero, ?_⟩
  intro q hq hqdvd
  have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp
    (hq.dvd_of_dvd_pow hqdvd)
  subst q
  exact pow_dvd_pow p hk

example : SumOfRPowerful 2 12 := by
  refine ⟨[4, 8], by decide, ?_, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl
  · exact ErdosProblem1107_prime_power_full 2 2 2 Nat.prime_two (by decide)
  · exact ErdosProblem1107_prime_power_full 2 3 2 Nat.prime_two (by decide)

-- Repeated summands are permitted; the r+1 boundary is attained.
example : SumOfRPowerful 2 3 := by
  refine ⟨[1, 1, 1], by decide, ?_, by decide⟩
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hx
  subst x
  exact Nat.isKFull_one 2

example : Nat.IsKFull 2 1 := Nat.isKFull_one 2
example : ¬ Nat.IsKFull 2 0 := Nat.not_isKFull_zero 2
example (h : eventually_sum_of_few_powerful_numbers) :
    ∀ᶠ n in Filter.atTop, ∃ s : List ℕ, s.length ≤ 4 ∧
      (∀ x ∈ s, Nat.IsKFull 3 x) ∧ s.sum = n := by
  have every_r : ∀ r : ℕ, 2 ≤ r → ∀ᶠ n in Filter.atTop, SumOfRPowerful r n := h
  exact every_r 3 (by decide)

-- Endpoint r=2 is retained in the quantified family, even though it is established separately.
example (h : eventually_sum_of_few_powerful_numbers) :
    ∀ᶠ n in Filter.atTop, SumOfRPowerful 2 n := by
  have every_r : ∀ r : ℕ, 2 ≤ r → ∀ᶠ n in Filter.atTop, SumOfRPowerful r n := h
  exact every_r 2 (by decide)

example (r n : ℕ) (h : SumOfRPowerful r n) :
    ∃ s : List ℕ, s.length ≤ r + 1 ∧ s.sum = n ∧ ∀ x ∈ s, 0 < x := by
  rcases h with ⟨s, hlength, hfull, hsum⟩
  refine ⟨s, hlength, hsum, ?_⟩
  intro x hx
  have full_number : Nat.IsKFull r x := hfull x hx
  exact Nat.pos_of_ne_zero full_number.1
