/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.RealSumProductExponent
import Mathlib.Tactic.NormNum

/-! # Tests for Elekes's lower bound -/

open MathlibExt.Combinatorics.RealSumProductExponentWanted
open scoped Pointwise

-- For A = {1, 3}, verify the finite 5/4 inequality (with constant 1) by taking fourth powers.
example :
    let A : Finset ℝ := {1, 3}
    A.card ^ 5 ≤ (max (A + A).card (A * A).card) ^ 4 := by
  intro A
  have hs : A + A = {2, 4, 6} := by
    ext y
    simp only [A, Finset.mem_add, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, and_or_left, exists_or, exists_eq_left]
    norm_num [or_assoc, eq_comm]
  have hp : A * A = {1, 3, 9} := by
    ext y
    simp only [A, Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton,
      or_and_right, and_or_left, exists_or, exists_eq_left]
    norm_num [or_assoc, eq_comm]
  rw [hs, hp]
  norm_num [A, Finset.card_insert_of_notMem]

example : elekesLowerBound := elekesLowerBound_holds
