/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA270966.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA270966

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA270966.MeaningShape.boundaryCheck1 :
  primeAdjacentPentagonalUniversality ↔
    (∀ n : ℕ, 0 < n → primeAdjacentPentagonalRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA270966.MeaningShape.boundaryCheck2 :
  primeAdjacentPentagonalSingletonClassification ↔
    (∀ n : ℕ, primeAdjacentPentagonalRepresentationCount n = 1 ↔ n = 1 ∨ n = 49 ∨ n = 608) :=
      Iff.rfl
