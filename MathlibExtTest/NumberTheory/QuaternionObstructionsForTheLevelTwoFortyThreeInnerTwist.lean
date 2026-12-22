/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.QuaternionObstructionsForTheLevelTwoFortyThreeInnerTwist

import Mathlib

open Matrix

example (a b : ℚ_[2]ˣ) (ha : (a : ℚ_[2]) = -3) (hb : (b : ℚ_[2]) = 6) :
    padicHilbertSymbol 2 a b = -1 := by
  exact (MetaMathlibExt.quaternion_obstructions_for_the_level_two_forty_three_inner_twist.{0}
    2 a b ha hb).1

example (α β s : ℂ) (hs : s ^ 2 = 6) (h : α + β = -s) (u : α * β = 5) :
    α ^ 2 + β ^ 2 = -4 := by
  linear_combination (α + β - s) * h + hs - 2 * u

example : ((6 - 2 * 2, 6 - 2 * 5, 6 - 2 * 11) : ℤ × ℤ × ℤ) = (2, -4, -16) := by decide
