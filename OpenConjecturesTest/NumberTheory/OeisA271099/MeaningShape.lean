/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA271099.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA271099
open scoped BigOperators

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271099.MeaningShape.boundaryCheck1 :
  weightedCubicUniversality ↔
    (∀ n : ℕ, weightedCubicRepresentationCount n > 0) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271099.MeaningShape.boundaryCheck2 :
  weightedCubicSingletonClassification ↔
    (∀ n : ℕ, weightedCubicRepresentationCount n = 1 ↔ n ∈ ({0, 1, 10, 14, 15, 17, 22, 38, 39, 45,
  47, 50, 52, 76, 102, 103, 188, 295, 366, 534} : Set ℕ)) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271099.MeaningShape.boundaryCheck3 :
  weightedQuarticUniversality ↔
    (∀ n : ℕ, ∃ s t u v x y z : ℕ, n = s ^ 4 + t ^ 4 + 2 * u ^ 4 + 2 * v ^ 4 + 3 * x ^ 4 + 3 * y ^
      4
  + 7 * z ^ 4) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271099.MeaningShape.boundaryCheck4 :
  weightedQuinticUniversality ↔
    (∀ n : ℕ, ∃ r s t u v w x y z : ℕ, n = r ^ 5 + s ^ 5 + t ^ 5 + u ^ 5 + 2 * v ^ 5 + 4 * w ^ 5 +
      6
  * x ^ 5 + 9 * y ^ 5 + 12 * z ^ 5) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA271099.MeaningShape.boundaryCheck5 :
  weightedPowerCoefficientBudgetUniversality ↔
    (∀ k : ℕ, 2 < k → ∃ c : Fin (2 * k - 1) → ℕ, (∀ i, 0 < c i) ∧ Set.range (fun x : Fin (2 * k -
      1)
  → ℕ => ∑ i, c i * (x i) ^ k) = Set.univ ∧ (∑ i, c i) = waringCoefficientBudget k) := Iff.rfl
