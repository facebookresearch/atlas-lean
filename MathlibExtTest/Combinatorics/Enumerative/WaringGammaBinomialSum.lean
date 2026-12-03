/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.WaringGammaBinomialSum
import Mathlib.Tactic.NormNum

open Finset MetaMathlibExt

private noncomputable def row (n : ℕ) (v : ℝ) : ℂ :=
  ∑ k ∈ range (n / 2 + 1), (-1) ^ k * (n : ℂ) / ((n : ℂ) - k) * ((n - k).choose k : ℂ) /
    2 ^ (4 * k) * gammaBinom (2 * k + v) ((2 * k + v) / 2)

-- Even order: evaluate the three terms, independently of the transform.
example : row 4 2 = 21 / 32 := by
  unfold row
  simp only [show 4 / 2 + 1 = 3 by decide, sum_range_succ, sum_range_zero]
  norm_num [Nat.choose, show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 4 2 = 6 from gammaBinom_natCast 4 2,
    show gammaBinom 6 3 = 20 from gammaBinom_natCast 6 3]

-- Evaluate the same row by the closed form, checking the public declaration.
example : row 4 2 = 21 / 32 := by
  rw [row, waring_sum_gammaBinom 4 (by decide) 2 (by norm_num)]
  norm_num [show gammaBinom 10 5 = 252 from gammaBinom_natCast 10 5,
    show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 6 1 = 6 by simpa using gammaBinom_natCast 6 1]

-- Smallest allowed order: the coefficient has no zero denominator.
example : row 1 0 = 1 := by
  rw [row, waring_sum_gammaBinom 1 (by decide) 0 (by norm_num)]
  norm_num [show gammaBinom 2 1 = 2 by simpa using gammaBinom_natCast 2 1,
    show gammaBinom 1 0 = 1 by simpa using gammaBinom_natCast 1 0,
    show gammaBinom 0 0 = 1 by simpa using gammaBinom_natCast 0 0]
