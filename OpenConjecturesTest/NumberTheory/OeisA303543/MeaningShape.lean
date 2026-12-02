/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA303543.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA303543

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA303543.MeaningShape.boundaryCheck1 :
  catalanTwoSquareUniversality ↔
    (∀ n : ℕ, 1 < n → ∃ a b k m : ℕ,
    a ≤ b ∧ 0 < k ∧ k ≤ m ∧ n = a ^ 2 + b ^ 2 + catalan k + catalan m) := Iff.rfl
