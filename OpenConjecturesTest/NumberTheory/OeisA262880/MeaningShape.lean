/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA262880.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA262880

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262880.MeaningShape.boundaryCheck1 :
  positiveTriangularCubicCoefficientUniversality ↔
    (∀ n : ℕ, 0 < n → ∀ p : ℕ × ℕ, p ∈ triangularCubicCoefficientPairs →
    ∃ w x y z : ℕ, 0 < w ∧
      n = (w + 1).choose 2 + x ^ 3 + p.1 * y ^ 3 + p.2 * z ^ 3) := Iff.rfl
