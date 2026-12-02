/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA275409.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA275409

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA275409.MeaningShape.boundaryCheck1 :
  squareLinearFormZeroClassification ↔
    (∀ n : ℕ, squareLinearFormRepresentationCount n > 0 ↔ n ∉ A275409_zero_set) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA275409.MeaningShape.boundaryCheck2 :
  squareLinearFormSingletonClassification ↔
    (∀ n : ℕ, squareLinearFormRepresentationCount n = 1 ↔ n ∈ A275409_one_set) := Iff.rfl
