/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA271026.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA271026

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271026.MeaningShape.boundaryCheck1 :
  seventhQuarticCubicUniversality ↔
    (∀ n : ℕ, seventhQuarticCubicPentagonalRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271026.MeaningShape.boundaryCheck2 :
  seventhQuarticCubicSingletonClassification ↔
    (∀ n : ℕ, seventhQuarticCubicPentagonalRepresentationCount n = 1 ↔ n ∈ A271026_unique_set) :=
      Iff.rfl
