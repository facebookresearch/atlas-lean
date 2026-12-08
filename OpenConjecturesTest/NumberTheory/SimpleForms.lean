/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import OpenConjectures.NumberTheory.OeisA256544.Statement
public import OpenConjectures.NumberTheory.OeisA262880.Statement
public import OpenConjectures.NumberTheory.OeisA275678.Statement
public import OpenConjectures.NumberTheory.OeisA303401.Statement
public import OpenConjectures.NumberTheory.OeisA303543.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.OeisA256544
open OpenConjectures.NumberTheory.OeisA262880
open OpenConjectures.NumberTheory.OeisA275678
open OpenConjectures.NumberTheory.OeisA303401
open OpenConjectures.NumberTheory.OeisA303543

-- The positive-divisor hypothesis excludes a real failure, rather than a convenience.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck1 : (2 + 1).choose 2 / 2 = 1 :=
  by decide
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck2 : (2 + 1).choose 2 / 3 = 1 :=
  by decide
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck3 : ¬ ∃ x y z : ℕ,
    1 = (x + 1).choose 2 / 0 + (y + 1).choose 2 / 0 + (z + 1).choose 2 / 0 := by simp
-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.sourceInterface1 :
    triangularQuotientThreeSumUniversality ↔ (∀ m : ℕ, 0 < m → ∀ n : ℕ, ∃ x y z : ℕ,
    n = (x + 1).choose 2 / m + (y + 1).choose 2 / m + (z + 1).choose 2 / m) := Iff.rfl

-- Coefficient endpoints and list cardinality come from the immutable source list.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck4 :
  triangularCubicCoefficientPairs.card = 18 := by decide
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck5 : (2, 34) ∈
  triangularCubicCoefficientPairs := by decide
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck6 : (2, 35) ∉
  triangularCubicCoefficientPairs := by decide
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck7 : (4, 10) ∈
  triangularCubicCoefficientPairs := by decide
-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.sourceInterface2 :
    positiveTriangularCubicCoefficientUniversality ↔ (∀ n : ℕ, 0 < n → ∀ p : ℕ × ℕ, p ∈
      triangularCubicCoefficientPairs →
    ∃ w x y z : ℕ, 0 < w ∧
      n = (w + 1).choose 2 + x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3) := Iff.rfl

-- The dyadic source part orders x against z, not against y.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck8 : ∃ k x y z : ℕ, 19 = 4 ^ k *
  (1 + 4 * x ^ 2 + y ^ 2) + z ^ 2 ∧ x ≤ z :=
  ⟨0, 0, 3, 3, by norm_num, by decide⟩
-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.sourceInterface3 :
    orderedDyadicFourSquareUniversality ↔ (∀ n : ℕ, 0 < n → ∃ k x y z : ℕ,
    n = 4 ^ k * (1 + 4 * x ^ 2 + y ^ 2) + z ^ 2 ∧ x ≤ z) := Iff.rfl

-- Two powers of three begin at one; the source starts at n=2.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck9 : ∃ a b c d : ℕ,
    2 = a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d :=
  ⟨0, 0, 0, 0, by norm_num⟩
-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.sourceInterface4 :
    pentagonalPowersOfThreeUniversality ↔ (∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
    n = a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d) := Iff.rfl

-- Catalan index one is permitted, and index zero is outside the source domain.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck10 : catalan 1 = 1 :=
  catalan_one
theorem OpenConjecturesTest.NumberTheory.SimpleForms.boundaryCheck11 : ∃ a b k m : ℕ, a ≤ b ∧ 0 <
  k ∧ k ≤ m ∧
    2 = a ^ 2 + b ^ 2 + catalan k + catalan m := by
  exact ⟨0, 0, 1, 1, by decide, by decide, by decide, by norm_num [catalan_one]⟩
-- Frozen source interface, without assuming the unproved target.
theorem OpenConjecturesTest.NumberTheory.SimpleForms.sourceInterface5 :
    catalanTwoSquareUniversality ↔ (∀ n : ℕ, 1 < n → ∃ a b k m : ℕ,
    a ≤ b ∧ 0 < k ∧ k ≤ m ∧ n = a ^ 2 + b ^ 2 + catalan k + catalan m) := Iff.rfl

/-- The canonical binomial coefficient agrees with the source triangular polynomial. -/
theorem OpenConjecturesTest.NumberTheory.SimpleForms.triangularChoose (x : ℕ) :
    (x + 1).choose 2 = x * (x + 1) / 2 := by
  rw [Nat.choose_two_right]
  simp [Nat.mul_comm]
