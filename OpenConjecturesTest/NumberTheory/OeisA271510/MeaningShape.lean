/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA271510.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA271510

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271510.MeaningShape.boundaryCheck1 :
  diagonalSquareFourSquareUniversality ↔
    (∀ n : ℕ, 0 < diagonalRestrictedFourSquareRepresentationCount n) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271510.MeaningShape.boundaryCheck2 :
  weightedDiagonalFourSquareUniversality ↔
    (∀ (b c : ℕ), (b = 48 ∧ c = 112) ∨
  (b = 63 ∧ c = 7) ∨
  (b = 112 ∧ c = 1008) ∨
  (b = 136 ∧ c = 24) ∨
  (b = 136 ∧ c = 216) ∨
  (b = 360 ∧ c = 40) ∨
  (b = 840 ∧ c = 280) ∨
  (b = 1008 ∧ c = 112) →
  ∀ n : ℕ, ∃ x y z w : ℕ,
    x^2 + y^2 + z^2 + w^2 = n ∧
    x ≥ y ∧
    IsSquare (9*x^2 + b*y^2 + c*z^2)) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271510.MeaningShape.boundaryCheck3 :
  weightedSecondDiagonalFourSquareUniversality ↔
    (∀ (b c : ℕ), (b = 80 ∧ c = 25) ∨
  (b = 81 ∧ c = 48) ∨
  (b = 144 ∧ c = 9) ∨
  (b = 144 ∧ c = 153) ∨
  (b = 177 ∧ c = 48) →
  ∀ n : ℕ, ∃ x y z w : ℕ,
    x^2 + y^2 + z^2 + w^2 = n ∧
    x ≥ y ∧
    IsSquare (16*x^2 + b*y^2 + c*z^2)) := Iff.rfl
