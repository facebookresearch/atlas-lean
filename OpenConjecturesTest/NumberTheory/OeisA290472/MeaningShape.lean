/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA290472.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA290472

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA290472.MeaningShape.boundaryCheck1 :
  positiveTernaryQuadraticProgressionUniversality ↔
    (∀ n : ℕ, positiveTernaryQuadraticRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA290472.MeaningShape.boundaryCheck2 :
  positiveTernaryQuadraticProgressionSingletonClassification ↔
    (∀ n : ℕ, positiveTernaryQuadraticRepresentationCount n = 1 ↔ n ∈ ({0, 1, 2, 4, 5, 9, 10, 12,
      14,
  16, 17, 24, 30, 34, 66, 84, 86, 116, 124, 152, 286} : Finset ℕ)) := Iff.rfl
