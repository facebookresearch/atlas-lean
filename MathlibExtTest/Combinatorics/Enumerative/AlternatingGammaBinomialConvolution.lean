/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.AlternatingGammaBinomialConvolution
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private noncomputable def row (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n + 1), (-1 : ℂ) ^ k * (n.choose k : ℂ) *
    gammaBinom (2 * k + v) ((2 * k + v) / 2) *
    gammaBinom (2 * n - 2 * k + v) ((2 * n - 2 * k + v) / 2) *
    (gammaBinom (n + v) ((2 * k + v) / 2))⁻¹

-- The even branch at n = 4 and v = 2 gives 16 * 6 * 2 / 3 = 64.
example : row 4 2 = 64 := by
  rw [row, sum_neg_one_pow_choose_gammaBinom_complement 4 2 (by norm_num),
    ite_eq_left (by decide : Even 4)]
  norm_num [show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 3 1 = 3 by simpa using gammaBinom_natCast 3 1, Nat.choose]

-- The odd branch also applies to a negative nonintegral parameter.
example : row 3 (-(1 / 2)) = 0 := by
  rw [row, sum_neg_one_pow_choose_gammaBinom_complement 3 _ (by norm_num),
    ite_eq_right (by decide : ¬ Even 3)]

-- Independently evaluate all three terms at n = 2 and v = 4: 28 - 40 + 28.
example : row 2 4 = 16 := by
  unfold row
  simp only [sum_range_succ, sum_range_zero]
  norm_num [show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2,
    show gammaBinom 8 4 = 70 from gammaBinom_natCast 8 4,
    show gammaBinom 6 2 = 15 from gammaBinom_natCast 6 2,
    show gammaBinom 6 3 = 20 from gammaBinom_natCast 6 3,
    show gammaBinom 6 4 = 15 from gammaBinom_natCast 6 4, Nat.choose]
