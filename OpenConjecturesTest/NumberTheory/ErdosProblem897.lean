/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.ErdosProblem897.Statement
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Nat.Prime.Infinite
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

open OpenConjectures.NumberTheory.ErdosProblem897

example : AdditiveOnPositiveCoprime (fun _ => 0) := by
  intro a b ha hb hc
  norm_num
example (f : ℕ → ℝ) (h : AdditiveOnPositiveCoprime f) : f 1 = 0 := by
  have h1 := h 1 1 (by decide) (by decide) (by decide)
  norm_num at h1
  linarith
example (f : ℕ → ℝ) (h : PrimePowerLogRatioUnbounded f) (B : ℝ) (N : ℕ) :
    ∃ q : ℕ, N ≤ q ∧ 1 < q ∧ B ≤ f q / Real.log q := by
  rcases h B N with ⟨p, k, hp, hk, hN, hB⟩
  have prime_base : Nat.Prime p := hp
  have positive_exponent : 0 < k := hk
  refine ⟨p ^ k, hN, ?_, hB⟩
  exact one_lt_pow₀ prime_base.one_lt (Nat.ne_of_gt positive_exponent)
example (f : ℕ → ℝ) (ha : AdditiveOnPositiveCoprime f)
    (hu : PrimePowerLogRatioUnbounded f)
    (hprime : ∀ k p : ℕ, 0 < k → p.Prime → f (p ^ k) = f p)
    (h : restricted_additive_difference_limsup) :
    Filter.atTop.limsup (fun n : ℕ =>
      (((f (n + 1) - f n) / Real.log n : ℝ) : EReal)) = ⊤ := h f ha hu (Or.inl hprime)
example (f : ℕ → ℝ) (ha : AdditiveOnPositiveCoprime f)
    (hu : PrimePowerLogRatioUnbounded f)
    (hprime : ∀ k p : ℕ, 0 < k → p.Prime → f (p ^ k) = (k : ℝ) * f p)
    (h : restricted_additive_difference_limsup) :
    Filter.atTop.limsup (fun n : ℕ =>
      (((f (n + 1) - f n) / Real.log n : ℝ) : EReal)) = ⊤ := h f ha hu (Or.inr hprime)

example : ¬ PrimePowerLogRatioUnbounded (fun _ => 0) := by
  intro h
  rcases h 1 0 with ⟨p, k, hp, hk, hN, hB⟩
  norm_num at hB

-- Countermodels distinguish the source witness premises from their weakened versions.
example : (0 : ℕ) ≤ 0 ∧ ¬ (0 : ℕ) < 0 := by decide
example : 1 < (4 : ℕ) ∧ ¬ Nat.Prime 4 := by decide

-- A concrete function makes the genuine positive-prime-power hypothesis nonvacuous.
example : PrimePowerLogRatioUnbounded (fun n : ℕ => (n : ℝ) * Real.log n) := by
  intro B N
  obtain ⟨M, hM⟩ := exists_nat_gt B
  obtain ⟨p, hbound, hp⟩ := Nat.exists_infinite_primes (max N (M + 2))
  refine ⟨p, 1, hp, by decide, ?_, ?_⟩
  · simpa only [pow_one] using (Nat.le_max_left N (M + 2)).trans hbound
  · simp only [pow_one]
    rw [mul_div_cancel_right₀ _ (ne_of_gt hp.log_pos)]
    have hMp : M ≤ p := (by omega : M ≤ max N (M + 2)).trans hbound
    exact hM.le.trans (by exact_mod_cast hMp)

-- The helper's primality restriction matters even outside the source's additive domain.
open Classical in
example : ¬ PrimePowerLogRatioUnbounded (fun n : ℕ =>
    if ¬ n.Prime ∧ Squarefree n then (n : ℝ) * Real.log n else 0) := by
  intro h
  rcases h 1 2 with ⟨p, k, hp, hk, hN, hB⟩
  have prime_base : Nat.Prime p := hp
  have positive_exponent : 0 < k := hk
  by_cases hk1 : k = 1
  · simp [hk1, prime_base] at hB
    norm_num at hB
  · have not_squarefree : ¬ Squarefree (p ^ k) := by
      intro hs
      have nonunit : ¬ IsUnit p := by
        simpa only [Nat.isUnit_iff] using prime_base.ne_one
      rcases hs.eq_zero_or_one_of_pow_of_not_isUnit nonunit with hk0 | hkeq
      · omega
      · exact hk1 hkeq
    simp [not_squarefree] at hB
    norm_num at hB
