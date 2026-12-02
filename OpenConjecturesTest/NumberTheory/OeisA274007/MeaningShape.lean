/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA274007.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA274007

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA274007.MeaningShape.boundaryCheck1 :
  fifthPowerPentagonalUniversality ↔
    (∀ n : ℕ, fifthPowerPentagonalRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA274007.MeaningShape.boundaryCheck2 :
  fifthPowerPentagonalSingletonClassification ↔
    (∀ n : ℕ, fifthPowerPentagonalRepresentationCount n = 1 ↔ n ∈ ({0, 11, 57, 198, 229, 232,
      1168,
  2624} : Finset ℕ)) := Iff.rfl
