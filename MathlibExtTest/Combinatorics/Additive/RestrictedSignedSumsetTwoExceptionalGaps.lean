/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import MathlibExt.Combinatorics.Additive.RestrictedSignedSumsetTwoExceptionalGaps

/-! # Concrete signed fourfold sums with two exceptional gaps -/

open MetaMathlibExt

private abbrev five : Fin 5 → ℤ := ![1, 2, 3, 5, 7]

example : ((restrictedSignedSumset 4 (orderedFinset five)).card : ℤ) ≥ 26 := by
  apply card_restrictedSignedSumset_four_ge_of_two_exceptional_gaps
  · decide
  · decide
  · decide

-- Enumerate the signed selections directly in the kernel, independently of the bound.
set_option maxRecDepth 8000 in
example : (restrictedSignedSumset 4 (orderedFinset five)).card = 33 := by decide +kernel
