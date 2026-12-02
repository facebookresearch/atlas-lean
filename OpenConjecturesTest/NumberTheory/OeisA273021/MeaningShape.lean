/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA273021.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA273021

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA273021.MeaningShape.boundaryCheck1 :
  signedBilinearFourSquareUniversality ↔
    (∀ n : ℕ, 0 < n → signedBilinearFourSquareRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA273021.MeaningShape.boundaryCheck2 :
  signedBilinearFourSquareSingletonClassification ↔
    (∀ n : ℕ, 0 < n → (signedBilinearFourSquareRepresentationCount n = 1 ↔ a273021_is_one_value
      n)) := Iff.rfl
