/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA282091.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA282091

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA282091.MeaningShape.boundaryCheck1 :
  parityOrderedCubicLinearFourSquareUniversality ↔
    (∀ n : ℕ, orderedCubicLinearFourSquareRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA282091.MeaningShape.boundaryCheck2 :
  orderedCubicLinearFourSquareUniversality ↔
    (∀ n : ℕ, ∃ x y z w : ℕ, n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ x ≤ y ∧ y ≤ z ∧ is_perfect_cube
      ((x
  : ℤ) + (y : ℤ) - (z : ℤ))) := Iff.rfl
