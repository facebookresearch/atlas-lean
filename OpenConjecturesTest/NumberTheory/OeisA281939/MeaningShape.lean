/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.OeisA281939.Statement

@[expose] public section

open OpenConjectures.NumberTheory.OeisA281939

-- Frozen clause interface; this is a structural check, not a proof of the target.
theorem OpenConjecturesTest.NumberTheory.OeisA281939.MeaningShape.boundaryCheck1 :
  signedLinearFourSquareUniversality ↔
    (∀ n : ℕ, signedLinearFourSquareRepresentationCount n > 0) := Iff.rfl
