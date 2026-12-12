/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Probability.BinaryTableCoordinates
import Mathlib.Tactic.NormNum

-- The extreme negative determinant puts all the mass off the diagonal.
example : BinaryTable.ofMargins (1 / 2 : ℚ) (1 / 2) (-1 / 4) (true, false) = 1 / 2 ∧
    BinaryTable.ofMargins (1 / 2 : ℚ) (1 / 2) (-1 / 4) (false, false) = 0 := by
  norm_num [BinaryTable.ofMargins]

-- A determinant just outside the admissible interval cannot define a probability law.
example : ¬ ∀ g, 0 ≤ BinaryTable.ofMargins (1 / 2 : ℚ) (1 / 2) (1 / 3) g := by
  rw [BinaryTable.ofMargins_nonneg_iff]
  norm_num
