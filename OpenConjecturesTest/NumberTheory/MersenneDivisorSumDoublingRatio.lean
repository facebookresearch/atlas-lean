/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import OpenConjectures.NumberTheory.MersenneDivisorSumDoublingRatio.Statement
public import Mathlib.Tactic.NormNum

@[expose] public section

open OpenConjectures.NumberTheory.MersenneDivisorSumDoublingRatio

example : mersenneDivisorSum 0 = 0 := by decide
example : mersenneDivisorSum 1 = 1 := by decide
example : mersenneDivisorSum 2 = 3 := by decide
example : mersenneDivisorSum 3 = 5 := by decide
example : mersenneDivisorSum 4 = 9 := by decide
example : (mersenneDivisorSum (2 * 1) : ℝ) / mersenneDivisorSum 1 = 3 := by
  norm_num [show mersenneDivisorSum 2 = 3 from by decide,
    show mersenneDivisorSum 1 = 1 from by decide]
example (h : mersenne_divisor_sum_doubling_ratio_tends_to_infinity) (B : ℝ) :
    ∀ᶠ n in Filter.atTop, B ≤ (mersenneDivisorSum (2 * n) : ℝ) / mersenneDivisorSum n :=
  (Filter.tendsto_atTop.mp h) B
