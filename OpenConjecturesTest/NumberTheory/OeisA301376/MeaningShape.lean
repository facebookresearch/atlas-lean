/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA301376.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA301376

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA301376.MeaningShape.boundaryCheck1 :
  dyadicHyperbolaSquareUniversality ↔
    (∀ (n : ℕ), n > 0 → dyadicHyperbolaFourSquareRepresentationCount n > 0) := Iff.rfl
