/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA279056.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA279056

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA279056.MeaningShape.boundaryCheck1 :
  asymmetricCubicFourSquarePositivity ↔
    (∀ (n : ℕ), n > 0 → 0 < asymmetricCubicFourSquareRepresentationCount n) := Iff.rfl
