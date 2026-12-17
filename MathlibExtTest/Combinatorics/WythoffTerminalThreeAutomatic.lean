/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WythoffTerminalThreeAutomatic

/-!
# Tests for the level-three Wythoff correction

The initial mex value forces every witness of the two formulas to take the value `2` at `1`.
-/

open MetaMathlibExt

example : ∃ g : ℕ → ℕ, IsFibonacciAutomatic g ∧ g 1 = 2 := by
  obtain ⟨g, hg, _, h⟩ := exists_fibonacciAutomatic_wythoffTerminal_three
  have hf : ⌊(2 : ℝ) * Real.goldenRatio⌋ = (3 : ℤ) := by
    apply Int.floor_eq_iff.mpr
    norm_num
    have h := mul_nonneg (sub_nonneg.mpr Real.one_lt_goldenRatio.le)
      (sub_nonneg.mpr Real.goldenRatio_lt_two.le)
    constructor <;> nlinarith [Real.goldenRatio_sq, Real.goldenRatio_lt_two]
  have ha := (h 0).1
  norm_num [wythoffMexA_zero, hf] at ha
  exact ⟨g, hg, by omega⟩
