/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA291624.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA291624

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA291624.MeaningShape.boundaryCheck1 :
  primeTripleFourSquareUniversality ↔
    (∀ (n : ℕ), n > 1 ∧ ¬ (4 ∣ n) → primeTripleFourSquareRepresentationCount n > 0) := Iff.rfl
