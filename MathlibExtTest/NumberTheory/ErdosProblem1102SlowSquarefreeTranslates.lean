/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Mathlib.Tactic.NormNum
import MathlibExt.NumberTheory.ErdosProblem1102SlowSquarefreeTranslates

open MathlibExt.NumberTheory.ErdosProblem1102Wanted

-- The first two shift conditions give residue 7 modulo 36. The initial 0 is
-- outside that residue class; the later terms are 7, 43, 79, and so on.
private def sample : ℕ → ℕ
  | 0 => 0
  | j + 1 => 36 * j + 7

example : StrictMono sample := by
  apply strictMono_nat_of_lt_succ
  intro j
  cases j <;> simp [sample]

example (j : ℕ) : (sample j : ℝ) / j ≤ 36 := by
  have hbound : sample j ≤ 36 * j := by
    cases j with
    | zero => simp [sample]
    | succ k => simp only [sample]; omega
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  rw [div_le_iff₀ (Nat.cast_pos.mpr hj)]
  exact_mod_cast hbound

-- Zero is the only value of the sample that gives squarefree sums for shifts 1 and 2.
example : Squarefree (1 + sample 0) ∧ Squarefree (2 + sample 0) := by
  simpa [sample] using Nat.prime_two.squarefree

example (j : ℕ) : ¬ Squarefree (1 + sample (j + 1)) ∧ ¬ Squarefree (2 + sample (j + 1)) := by
  constructor
  · intro h
    refine Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two ⟨9 * j + 2, ?_⟩
    simp [sample]
    omega
  · intro h
    refine Nat.squarefree_iff_prime_squarefree.mp h 3 (by decide) ⟨4 * j + 1, ?_⟩
    simp [sample]
    omega

-- The isolated dip tests the bound at index two, not just along the tail.
private def dipRate (j : ℕ) : ℕ := if j = 2 then 1 else j + 2

example : ¬ Monotone dipRate := by
  intro h
  have h12 := h (show (1 : ℕ) ≤ 2 by decide)
  norm_num [dipRate] at h12

example : ∃ A : ℕ → ℕ, StrictMono A ∧ HasPropertyP (Set.range A) ∧
    A 0 = 0 ∧ A 1 = 1 ∧ A 2 = 2 := by
  have hf : Filter.Tendsto dipRate Filter.atTop Filter.atTop := by
    apply Filter.tendsto_atTop_atTop.mpr
    intro k
    refine ⟨max k 3, fun j hj => ?_⟩
    have hj2 : j ≠ 2 := by omega
    simp only [dipRate, ite_eq_right hj2]
    omega
  have hpos (j : ℕ) : dipRate j ≠ 0 := by
    by_cases hj : j = 2 <;> simp [dipRate, hj]
  obtain ⟨A, hmono, hP, hbound⟩ := arbitrarilySlowP_holds.exists_sequence dipRate hf hpos
  have hb := hbound 2
  have hle : A 2 ≤ 2 := by
    have hreal : (A 2 : ℝ) ≤ 2 := by
      norm_num [dipRate] at hb
      exact (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp hb |>.trans_eq (one_mul _)
    exact_mod_cast hreal
  have h01 : A 0 < A 1 := hmono (by decide)
  have h12 : A 1 < A 2 := hmono (by decide)
  exact ⟨A, hmono, hP, by omega, by omega, by omega⟩
