/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FurstenbergPrimeMultiplesUnionNotClosed

open MetaMathlibExt

example : ∃ T : TopologicalSpace ℤ, letI := T
    ¬IsClosed (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) := by
  obtain ⟨T,_,_,_,_,_,h⟩ := furstenberg_prime_multiples_union_not_closed
  exact ⟨T,h⟩

-- The same topology witness: its neighbourhood rule, the exact union (it contains `0` and the
-- negative nonunit `-4`, and excludes `-1` and `1`), and nonclosedness of that union.
example : ∃ T : TopologicalSpace ℤ, letI := T
    (∀ U : Set ℤ, IsOpen U ↔ ∀ a ∈ U, ∃ m : ℕ, 0 < m ∧ {z : ℤ | z ≡ a [ZMOD (m:ℤ)]} ⊆ U) ∧
    (0 : ℤ) ∈ (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) ∧
    (-4 : ℤ) ∈ (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) ∧
    (-1 : ℤ) ∉ (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) ∧
    (1 : ℤ) ∉ (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) ∧
    ¬IsClosed (⋃ p : Nat.Primes, {z : ℤ | (p.val:ℤ) ∣ z}) := by
  obtain ⟨T,rule,_,_,_,union,h⟩ := furstenberg_prime_multiples_union_not_closed
  refine ⟨T,rule,?_,?_,?_,?_,h⟩ <;> rw [union] <;> decide
