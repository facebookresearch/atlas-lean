/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA256544.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA256544

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA256544.MeaningShape.boundaryCheck1 :
  triangularQuotientThreeSumUniversality ↔
    (∀ m : ℕ, 0 < m → ∀ n : ℕ, ∃ x y z : ℕ,
    n = (x + 1).choose 2 / m + (y + 1).choose 2 / m + (z + 1).choose 2 / m) := Iff.rfl
