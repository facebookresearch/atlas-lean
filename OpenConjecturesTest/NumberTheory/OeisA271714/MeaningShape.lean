/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA271714.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA271714

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271714.MeaningShape.boundaryCheck1 :
  pythagoreanFourSquareUniversality ↔
    (∀ n : ℕ, 0 < n → pythagoreanRestrictedFourSquareRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271714.MeaningShape.boundaryCheck2 :
  pythagoreanFourSquareSingletonClassification ↔
    (∀ n : ℕ, pythagoreanRestrictedFourSquareRepresentationCount n = 1 ↔ 0 < n ∧ (n ∈ ({7, 9, 19,
      49,
  133, 589} : Set ℕ) ∨ (∃ k : ℕ, n = 2 ^ k) ∨ (∃ k : ℕ, n = 3 * 2 ^ k) ∨ (∃ k q : ℕ, q ∈ ({14, 67,
  71, 199} : Set ℕ) ∧ n = 4 ^ k * q))) := Iff.rfl
