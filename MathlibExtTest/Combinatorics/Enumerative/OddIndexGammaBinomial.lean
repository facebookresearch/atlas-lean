/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.OddIndexGammaBinomial
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private noncomputable def leftRow (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ Icc 1 n,
    ((2 * n).choose (2 * k - 1) : ℂ) * ((2 * (n - k + 1)).choose (n - k + 1) : ℂ) *
      gammaBinom (2 * k - 1 + v) ((2 * k - 1 + v) / 2) *
      (gammaBinom ((2 * n + v + 1) / 2) ((n : ℂ) - k + 1))⁻¹

-- The two terms of the left sum give 16 + 16, without using the identity.
example : leftRow 2 1 = 32 := by
  rw [leftRow, show Icc (1 : ℕ) 2 = {1, 2} by decide]
  norm_num [Nat.choose, show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2,
    show gammaBinom 3 1 = 3 by simpa using gammaBinom_natCast 3 1,
    show gammaBinom 3 2 = 3 from gammaBinom_natCast 3 2]

-- The same value comes from just one term on the right.
example : leftRow 2 1 = 32 := by
  rw [leftRow, sum_choose_two_mul_sub_one_gammaBinom_odd 2 1 (by norm_num)]
  norm_num [Nat.choose, show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1]

-- At order zero both odd-index intervals are empty, including for nonintegral parameters.
example : leftRow 0 (-(1 / 2)) = 0 := by
  rw [leftRow, sum_choose_two_mul_sub_one_gammaBinom_odd 0 _ (by norm_num)]
  simp
