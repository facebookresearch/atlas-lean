/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA262813.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA262813

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262813.MeaningShape.boundaryCheck1 :
  cubeSquareTriangularUniversality ↔
    (∀ n : ℕ, 0 < n → cubeSquareTriangularRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262813.MeaningShape.boundaryCheck2 :
  cubeSquareTriangularSingletonClassification ↔
    (∀ n : ℕ, 0 < n → (cubeSquareTriangularRepresentationCount n = 1 ↔ n ∈ ({1, 9, 21, 35, 98,
      152,
  306} : Finset ℕ))) := Iff.rfl
