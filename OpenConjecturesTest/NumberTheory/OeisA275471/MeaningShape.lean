/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA275471.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA275471

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA275471.MeaningShape.boundaryCheck1 :
  squareDyadicFourSquareExceptionalUniversality ↔
    (∀ n : ℕ, n > 0 → (squareDyadicFourSquareRepresentationCount n > 0 ↔ n ≠ 449)) := Iff.rfl
