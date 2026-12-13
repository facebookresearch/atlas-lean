/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AscendingNaplesOneFineNumber
import Mathlib.Tactic.NormNum

/-! # Small ascending one-Naples counts and the Fine-number index shift -/

open MetaMathlibExt

example : ascendingNaplesOneCount 0 1 = 0 := by decide
example : ascendingNaplesOneCount 1 1 = 1 := by decide
example : ascendingNaplesOneCount 2 1 = 2 := by decide
example : ascendingNaplesOneCount 3 1 = 6 := by decide

example : (ascendingNaplesOneCount 4 1 : ℚ) = 18 := by
  rw [ascendingNaplesOneCount_one_eq_fineNumber]
  norm_num [fineNumber, Finset.sum_range_succ, Nat.choose]
