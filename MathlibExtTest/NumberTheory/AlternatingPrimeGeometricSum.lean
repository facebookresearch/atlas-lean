/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum.Prime
import MathlibExt.NumberTheory.AlternatingPrimeGeometricSum

/-! # Tests for alternating prime geometric sums -/

namespace MathlibExtTest.NumberTheory.AlternatingPrimeGeometricSum

open MathlibExt.NumberTheory.GeometricSumsTwoSquaresWanted

example : ∃ a b : ℕ, (73 : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ∧ Nat.Coprime a b := by
  have h := (altGeomSum_pythagorean 3 2 (by decide) (by decide) ⟨1, rfl⟩ (by decide)).2
  norm_num [Finset.sum_range_succ] at h
  exact h

example : ∃ a b : ℕ, (6481 : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 ∧ Nat.Coprime a b := by
  have h := (altGeomSum_pythagorean 3 4 (by decide) (by decide) ⟨2, rfl⟩ (by decide)).2
  norm_num [Finset.sum_range_succ] at h
  exact h

example (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ 375601) : q = 2 ∨ q % 4 = 1 := by
  apply (altGeomSum_pythagorean 5 2 (by decide) (by decide) ⟨1, rfl⟩ (by decide)).1 q hq
  norm_num [Finset.sum_range_succ]
  exact hd

-- The three exponent cases, computing the alternating sums and the two squares separately.
example : (∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (5 : ℤ) ^ (0 * j)) = 1 ∧
    (1 : ℤ) ^ 2 + 0 ^ 2 = 1 := by
  norm_num [Finset.sum_range_succ]

example : (∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (5 : ℤ) ^ (1 * j)) = 521 ∧
    (11 : ℤ) ^ 2 + 20 ^ 2 = 521 := by
  norm_num [Finset.sum_range_succ]

example : (∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (5 : ℤ) ^ (2 * j)) = 375601 ∧
    (120 : ℤ) ^ 2 + 601 ^ 2 = 375601 := by
  norm_num [Finset.sum_range_succ]

-- Check the prime factors independently, including the fact that `521` is prime.
example : (1 : ℕ).primeFactors = ∅ := by simp

example : (521 : ℕ).primeFactors = {521} ∧ 521 % 4 = 1 := by
  exact ⟨(by norm_num : Nat.Prime 521).primeFactors, by decide⟩

example : (375601 : ℕ).primeFactors = {41, 9161} ∧ 41 % 4 = 1 ∧ 9161 % 4 = 1 := by
  have h₁ : Nat.Prime 41 := by norm_num
  have h₂ : Nat.Prime 9161 := by norm_num
  refine ⟨?_, by decide, by decide⟩
  rw [show (375601 : ℕ) = 41 * 9161 by decide, Nat.primeFactors_mul h₁.ne_zero h₂.ne_zero,
    h₁.primeFactors, h₂.primeFactors]
  simp

example (q : ℕ) (hq : q.Prime) (hd : (q : ℤ) ∣ 521) : q = 2 ∨ q % 4 = 1 := by
  apply (altGeomSum_pythagorean_one_mod_four 5 1 (by decide) (by decide)).1 q hq
  norm_num [Finset.sum_range_succ]
  exact hd

example : ∃ a b : ℕ, (521 : ℤ) = (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
  have h := (altGeomSum_pythagorean_one_mod_four 5 1 (by decide) (by decide)).2
  norm_num [Finset.sum_range_succ] at h
  exact h

end MathlibExtTest.NumberTheory.AlternatingPrimeGeometricSum
