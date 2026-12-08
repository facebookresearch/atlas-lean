/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA271644.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA271644

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.MeaningShape.boundaryCheck1 :
  bilinearSquareFourSquareUniversality ↔
    (∀ n : ℕ, 0 < n → bilinearRestrictedFourSquareRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271644.MeaningShape.boundaryCheck2 :
  bilinearSquareFourSquareSingletonClassification ↔
    (∀ n : ℕ, 0 < n → (bilinearRestrictedFourSquareRepresentationCount n = 1 ↔ n = 3 ∨ n = 7 ∨ n =
      15
  ∨ n = 47 ∨ n = 71 ∨ n = 379 ∨ (∃ k : ℕ, n = 4 ^ k))) := Iff.rfl
