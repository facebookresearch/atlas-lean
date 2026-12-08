/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA264010.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA264010

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA264010.MeaningShape.boundaryCheck1 :
  primeRestrictedPolygonalUniversality ↔
    (∀ n : ℕ, 2 < n → squarePronicTriangularPrimeRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA264010.MeaningShape.boundaryCheck2 :
  primeRestrictedPolygonalSingletonClassification ↔
    (∀ n : ℕ, 2 < n → (squarePronicTriangularPrimeRepresentationCount n = 1 ↔ n ∈ ({3, 4, 5, 6,
      10,
  11, 15, 20, 29, 1125} : Finset ℕ))) := Iff.rfl
