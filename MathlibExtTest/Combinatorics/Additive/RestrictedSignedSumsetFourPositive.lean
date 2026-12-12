/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetFourPositive

open MetaMathlibExt

-- The first induction step is sharp for a scaled odd progression.
example : ((restrictedSignedSumset 4 (scaleFinset 2 (oddProgression 6))).card : ℤ) = 33 := by
  have h := card_restrictedSignedSumset_four_ge 6 (scaleFinset 2 (oddProgression 6))
    (by decide) (by decide) (by decide)
  exact h.2.mpr ⟨2, by decide, by decide, rfl⟩

-- With the same prefix, either direction of a gap deviation gives strictness.
example : 33 < ((restrictedSignedSumset 4 {1, 3, 5, 7, 9, 10}).card : ℤ) := by
  decide +kernel

example : 33 < ((restrictedSignedSumset 4 {1, 3, 5, 7, 9, 12}).card : ℤ) := by
  decide +kernel
