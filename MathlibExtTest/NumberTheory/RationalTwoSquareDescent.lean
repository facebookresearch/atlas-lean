/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.RationalTwoSquareDescent

import Mathlib.Tactic.NormNum

open MetaMathlibExt MathlibExt.NumberTheory.ThreeIntegersSymmetricSquaresWanted

-- Nonintegral input: the test on the integer 5·2 certifies 5/2.
example : IsSumTwoSquaresℚ (⟨5, 2, by decide, by decide⟩ : ℚ) := by
  apply (rat_sum_two_squares_iff_num_mul_den _).mpr
  exact ⟨1, 3, by norm_num⟩
