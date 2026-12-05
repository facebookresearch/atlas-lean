/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Additive.SquareWeightedFourTermPattern
import Mathlib.Algebra.BigOperators.Fin

/-! # Tests for the four-term square-weighted obstruction -/

open MetaMathlibExt

-- Check the eligible weights at the two moduli without evaluating an ATLAS definition.
example : ∀ x : ZMod 3, (∃ y : ZMod 3, x = y ^ 2) ↔ (x = 0 ∨ x = 1) := by decide

example : ∀ x : ZMod 9, (∃ y : ZMod 9, x = y ^ 2) ↔
    (x = 0 ∨ x = 1 ∨ x = 4 ∨ x = 7) := by decide

-- On (1, 1) modulo 3, the only vanishing sum with these weights uses no positions.
example : ∀ a b : Fin 2,
    (![0, 1] : Fin 2 → ZMod 3) a + ![0, 1] b = 0 → a = 0 ∧ b = 0 := by decide

-- On (1, 1, 3, 3) modulo 9, allow zero weights for omitted positions and check all 256 choices.
example : let s : Fin 4 → ZMod 9 := ![0, 1, 4, 7]
    ∀ a b c d, s a + s b + 3 * s c + 3 * s d = 0 → a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 := by decide

-- A client obtains the prime-level premise from the public unit-pair existence theorem.
example : ∃ w₁ w₂ : ZMod (3 ^ 2),
    ¬ HasWeightedZeroSumSubseq (squareSet (3 ^ 2)) ![w₁, w₂, 3 * w₁, 3 * w₂] := by
  obtain ⟨w₁, w₂, hw₁, hw₂, h⟩ := exists_pair_units_avoiding_prime_squareWeights (3 ^ 2)
    (by decide) (by decide)
  exact ⟨w₁, w₂, by
    simpa only [one_mul, Nat.cast_ofNat] using
      no_squareWeightedSubseq_fourTerm_pattern 3 2 (by decide)
        (by decide) ⟨1, rfl⟩ w₁ w₂ 1 hw₁ hw₂ isUnit_one (h 3 (by decide) (by decide))⟩
