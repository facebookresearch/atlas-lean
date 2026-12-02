/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA262824.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA262824

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck1 :
  squareCubicCubicTripleUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 3) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck2 :
  squareTwoCubicsFourfoldCubicUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 4 * z ^ 3) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck3 :
  squareTwoCubicsFivefoldCubicUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 5 * z ^ 3) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck4 :
  squareTwoCubicsSixfoldCubicUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 3) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck5 :
  squareTwoCubicsQuarticUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + z ^ 4) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck6 :
  squareTwoCubicsTripleQuarticUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 3 * z ^ 4) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck7 :
  squareTwoCubicsSixfoldQuarticUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = w ^ 2 + x ^ 3 + 2 * y ^ 3 + 6 * z ^ 4) := Iff.rfl

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA262824.MeaningShape.boundaryCheck8 :
  doubleSquareTwoCubicsQuarticUniversality ↔
    (∀ n : ℕ, ∃ w x y z : ℕ, n = 2 * w ^ 2 + x ^ 3 + 4 * y ^ 3 + z ^ 4) := Iff.rfl
