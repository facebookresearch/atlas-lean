/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MultiplierSequenceTest
import Mathlib.Tactic.NormNum

open Polynomial Finset MetaMathlibExt

-- Specialize the small family of tests to preservation on every real-split input.
private theorem necessary (n : ℕ) (t : ℕ → ℝ)
    (h : ∀ p : ℝ[X], p.natDegree ≤ n → p.Splits →
      (∑ k ∈ range (n + 1), C (p.coeff k * t k) * X ^ k).Splits) :
    (∀ i j l : ℕ, i ≤ j → j ≤ l → l ≤ n → t i ≠ 0 → t l ≠ 0 → t j ≠ 0) ∧
    (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).Splits ∧
    ((∀ x ∈ (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, 0 ≤ x) ∨
      ∀ x ∈ (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, x ≤ 0) := by
  have hplus : (X + 1 : ℝ[X]).Splits := by simpa using Splits.X_add_C (1 : ℝ)
  apply multiplier_sign_of_tests
  · intro i d hi
    apply h _ _ ((Splits.X_pow i).mul (hplus.pow d))
    exact natDegree_mul_le.trans (by simpa using hi)
  · intro i d hi
    apply h _ _ ((Splits.X_pow i).mul ((hplus.pow d).mul (Splits.X_sub_C 1)))
    refine natDegree_mul_le.trans ((add_le_add le_rfl natDegree_mul_le).trans ?_)
    rw [natDegree_X_sub_C]
    simpa using hi

-- The exact forward implication, with no sign or support assumptions.
example (n : ℕ) (t : ℕ → ℝ)
    (h : ∀ p : ℝ[X], p.natDegree ≤ n → p.Splits →
      (∑ k ∈ range (n + 1), C (p.coeff k * t k) * X ^ k).Splits) :
    (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).Splits ∧
    ((∀ x ∈ (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, 0 ≤ x) ∨
      ∀ x ∈ (∑ k ∈ range (n + 1), C ((n.choose k : ℝ) * t k) * X ^ k).roots, x ≤ 0) :=
  (necessary n t h).2

-- A gap of length two with opposite signs at the endpoints.
example : ¬ ∀ p : ℝ[X], p.natDegree ≤ 3 → p.Splits →
    (∑ k ∈ range 4, C (p.coeff k * (if k = 0 then 1 else if k = 3 then -1 else 0)) * X ^ k).Splits := by
  intro h
  have hs := (necessary 3 (fun k => if k = 0 then 1 else if k = 3 then -1 else 0) h).1
  exact hs 0 2 3 (by decide) (by decide) le_rfl (by norm_num) (by norm_num) (by norm_num)

-- All weights are nonzero. The binomial polynomial splits, but its roots −1 and 2
-- show why splitting alone is not enough.
example : ¬ ∀ p : ℝ[X], p.natDegree ≤ 2 → p.Splits →
    (∑ k ∈ range 3, C (p.coeff k * (if k = 0 then -2 else if k = 1 then -1 / 2 else 1)) *
      X ^ k).Splits := by
  intro h
  have hs := (necessary 2 (fun k => if k = 0 then -2 else if k = 1 then -1 / 2 else 1) h).2.2
  let q := ∑ k ∈ range 3, C ((Nat.choose 2 k : ℝ) *
    (if k = 0 then -2 else if k = 1 then -1 / 2 else 1)) * X ^ k
  have hq : q ≠ 0 := by
    intro hz
    have he := congrArg (eval (0 : ℝ)) hz
    norm_num [q, sum_range_succ, Nat.choose] at he
  have hneg : (-1 : ℝ) ∈ q.roots := by
    rw [mem_roots hq, IsRoot.def]
    norm_num [q, sum_range_succ, Nat.choose]
  have hpos : (2 : ℝ) ∈ q.roots := by
    rw [mem_roots hq, IsRoot.def]
    norm_num [q, sum_range_succ, Nat.choose]
  rcases hs with ha | hb
  · exact (by norm_num : ¬ (0 : ℝ) ≤ -1) (ha _ hneg)
  · exact (by norm_num : ¬ (2 : ℝ) ≤ 0) (hb _ hpos)
