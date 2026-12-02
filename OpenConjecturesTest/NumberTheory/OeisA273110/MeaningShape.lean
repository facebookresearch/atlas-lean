/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA273110.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA273110

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA273110.MeaningShape.boundaryCheck1 :
  pythagoreanLegFourSquareUniversality ↔
    (∀ n : ℕ, 0 < n → pythagoreanLegFourSquareRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA273110.MeaningShape.boundaryCheck2 :
  pythagoreanLegFourSquareSingletonClassification ↔
    (∀ n : ℕ, pythagoreanLegFourSquareRepresentationCount n = 1 ↔ ∃ k m : ℕ, m ∈ A273110_set_M ∧ n
      =
  4 ^ k * m) := Iff.rfl
