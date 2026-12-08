/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA303401.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA303401

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA303401.MeaningShape.boundaryCheck1 :
  pentagonalPowersOfThreeUniversality ↔
    (∀ n : ℕ, 1 < n → ∃ a b c d : ℕ,
    n = a * (3 * a - 1) / 2 + b * (3 * b - 1) / 2 + 3 ^ c + 3 ^ d) := Iff.rfl
