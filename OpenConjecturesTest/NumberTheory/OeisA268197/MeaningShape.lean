/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA268197.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA268197

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA268197.MeaningShape.boundaryCheck1 :
  linearSquareFourSquareUniversality ↔
    (∀ n : ℕ, 0 < n → linearRestrictedFourSquareRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA268197.MeaningShape.boundaryCheck2 :
  linearSquareFourSquareSingletonClassification ↔
    (∀ n : ℕ, linearRestrictedFourSquareRepresentationCount n = 1 ↔ n = 3 ∨ n = 7 ∨ n = 15 ∨ n =
      23 ∨
  n = 43 ∨ n = 55 ∨ n = 463 ∨ (∃ k : ℕ, n = 4 ^ k * 1 ∨ n = 4 ^ k * 31 ∨ n = 4 ^ k * 34)) :=
    Iff.rfl
