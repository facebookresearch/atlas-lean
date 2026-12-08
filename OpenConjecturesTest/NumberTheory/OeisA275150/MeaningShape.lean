/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA275150.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA275150

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA275150.MeaningShape.boundaryCheck1 :
  ternaryPowerFormInfinitelyManyOmissions ↔
    (∀ a b c i j k : ℕ, 0 < a → 0 < b → 0 < c → 1 < i → 1 < j → 1 < k →
    Set.Infinite {n : ℕ+ | ¬ ∃ x y z : ℕ, (n : ℕ) = a * x ^ i + b * y ^ j + c * z ^ k}) := Iff.rfl
