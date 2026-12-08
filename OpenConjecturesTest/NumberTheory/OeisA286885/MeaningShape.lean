/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA286885.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA286885

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA286885.MeaningShape.boundaryCheck1 :
  ternaryQuadraticProgressionUniversality ↔
    (∀ n : ℕ, ternaryQuadraticRepresentationCount n > 0) := Iff.rfl
