/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA264025.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA264025

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA264025.MeaningShape.boundaryCheck1 :
  primeRestrictedSecondHexagonalUniversality ↔
    (∀ n : ℕ, 0 < n → squareHexagonalTriangularPrimeRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA264025.MeaningShape.boundaryCheck2 :
  primeRestrictedSecondHexagonalSingletonClassification ↔
    (∀ n : ℕ, squareHexagonalTriangularPrimeRepresentationCount n = 1 ↔ n ∈ ({1, 2, 3, 8, 9, 23,
      30,
  44, 48, 198, 219, 1344} : Finset ℕ)) := Iff.rfl
