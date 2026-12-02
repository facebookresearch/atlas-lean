/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA275678.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA275678

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA275678.MeaningShape.boundaryCheck1 :
  orderedDyadicFourSquareUniversality ↔
    (∀ n : ℕ, 0 < n → ∃ k x y z : ℕ,
    n = 4 ^ k * (1 + 4 * x ^ 2 + y ^ 2) + z ^ 2 ∧ x ≤ z) := Iff.rfl
