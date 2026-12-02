/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA279612.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA279612

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA279612.MeaningShape.boundaryCheck1 :
  powerOfFourLinearFormUniversality ↔
    (∀ n : ℕ, 0 < n → powerOfFourLinearFormRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA279612.MeaningShape.boundaryCheck2 :
  powerOfFourLinearFormSingletonClassification ↔
    (∀ n : ℕ, 0 < n → (powerOfFourLinearFormRepresentationCount n = 1 ↔ ∃ k q, q ∈ Q ∧ n = 16 ^ k
      *
  q)) := Iff.rfl
