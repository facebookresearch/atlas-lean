/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA275298.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA275298

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA275298.MeaningShape.boundaryCheck1 :
  orderedCubicFourSquarePositivity ↔
    (∀ (n : ℕ), n > 0 → orderedCubicFourSquareRepresentationCount n > 0) := Iff.rfl
