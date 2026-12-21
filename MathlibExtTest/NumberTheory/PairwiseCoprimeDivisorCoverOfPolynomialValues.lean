/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PairwiseCoprimeDivisorCoverOfPolynomialValues
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

open MetaMathlibExt

example (f : Polynomial ℤ) (h : ∀ n : ℤ, 6 ∣ f.eval n ∨ 35 ∣ f.eval n) :
    (∀ n : ℤ, 6 ∣ f.eval n) ∨ (∀ n : ℤ, 35 ∣ f.eval n) := by
  have hn : ∀ m ∈ ({6,35} : Finset ℤ), m ≠ 0 := by simp
  have co : (({6,35} : Finset ℤ) : Set ℤ).Pairwise (fun a b ↦ a.natAbs.Coprime b.natAbs) := by
    intro a A b B ne; simp only [Finset.mem_coe,Finset.mem_insert,Finset.mem_singleton] at A B
    rcases A with rfl|rfl <;> rcases B with rfl|rfl <;> first | contradiction | decide
  obtain ⟨m,M,H⟩ := pairwise_coprime_divisor_cover_of_polynomial_values f {6,35} hn co (by
    intro n; rcases h n with H|H
    · exact ⟨6,by simp,H⟩
    · exact ⟨35,by simp,H⟩)
  simp only [Finset.mem_insert,Finset.mem_singleton] at M; rcases M with rfl|rfl
  · exact Or.inl H
  · exact Or.inr H

-- A signed member: for `S = {-6, 11, 35}` and `f(X) = 3X(X - 1)` the cover holds through `-6`,
-- since a product of consecutive integers is even, while `f(2) = 6` rules out `11` and `35`. The
-- theorem returns a member of the original signed set, and that member is `-6`.
example : ∃ m ∈ ({-6, 11, 35} : Finset ℤ), m = -6 ∧
    ∀ n : ℤ, m ∣ (Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1) : Polynomial ℤ).eval n := by
  have hn : ∀ m ∈ ({-6, 11, 35} : Finset ℤ), m ≠ 0 := by simp
  have co : (({-6, 11, 35} : Finset ℤ) : Set ℤ).Pairwise
      (fun a b ↦ a.natAbs.Coprime b.natAbs) := by
    intro a A b B ne; simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at A B
    rcases A with rfl|rfl|rfl <;> rcases B with rfl|rfl|rfl <;> first | contradiction | decide
  have six (n : ℤ) : (-6 : ℤ) ∣ 3 * n * (n - 1) := by
    obtain ⟨k, hk⟩ := Int.even_mul_succ_self (n - 1)
    exact ⟨-k, by linear_combination 3 * hk⟩
  obtain ⟨m, M, H⟩ := pairwise_coprime_divisor_cover_of_polynomial_values
    (Polynomial.C 3 * Polynomial.X * (Polynomial.X - 1)) _ hn co
    (fun n ↦ ⟨-6, by simp, by simpa using six n⟩)
  refine ⟨m, M, ?_, H⟩
  have two := H 2
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] at two
  simp only [Finset.mem_insert, Finset.mem_singleton] at M
  rcases M with rfl|rfl|rfl
  · rfl
  · norm_num at two
  · norm_num at two
