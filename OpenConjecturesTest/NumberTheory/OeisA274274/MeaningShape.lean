/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA274274.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA274274

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA274274.MeaningShape.boundaryCheck1 :
  cubeTwoSquareShiftTwoUniversality ↔
    (∀ n : ℕ, 2 ≤ n → cubeTwoSquareRepresentationCount n ≠ 0 ∨ cubeTwoSquareRepresentationCount (n
      -
  2) ≠ 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA274274.MeaningShape.boundaryCheck2 :
  cubeTwoSquareShiftSixUniversality ↔
    (∀ n : ℕ, 6 ≤ n → cubeTwoSquareRepresentationCount n ≠ 0 ∨ cubeTwoSquareRepresentationCount (n
      -
  6) ≠ 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA274274.MeaningShape.boundaryCheck3 :
  cubeTwoSquareExceptionalUniversality ↔
    (∀ n : ℕ, has_form_two_pow_k_times_four_m_plus_one n → (n ≠ 813 ∧ n ≠ 4404 ∧ n ≠ 6420 ∧ n ≠
  28804) → cubeTwoSquareRepresentationCount n ≠ 0) := Iff.rfl
