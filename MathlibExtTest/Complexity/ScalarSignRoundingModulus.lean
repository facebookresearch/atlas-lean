/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.ScalarSignRoundingModulus
import Mathlib.Tactic.NormNum

open MathlibExt.Analysis Finset
open scoped BigOperators

example (x a : ℝ) (ha : |a| = 1) (hx : 3 ≤ |x ^ 2 - 1|) : 1 ≤ |x - a| := by
  have m := (scalar_sign_rounding_modulus 3 (by norm_num)).1.2
    (show |x - a| ∈ {d : ℝ | ∃ y b : ℝ, |b| = 1 ∧ 3 ≤ |y^2 - 1| ∧ d = |y-b|} from
      ⟨x, a, ha, hx, rfl⟩)
  have sq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 + 3)
  have sign := Real.sqrt_nonneg (1 + 3)
  rw [show Real.sqrt (1 + 3) = 2 by nlinarith only [sq,sign]] at m
  linarith
