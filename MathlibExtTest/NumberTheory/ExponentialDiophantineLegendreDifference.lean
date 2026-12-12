/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExponentialDiophantineLegendreDifference
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.LegendreSymbol

open MathlibExt.NumberTheory.ExponentialDiophantineWanted

-- Here the possible boundary square would be 12, so only the trivial solution remains.
example (x y z : ℕ) (h : 13 ^ x = 7 ^ y + z ^ 2) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  obtain hs | ⟨_, _, hz⟩ := (pow_sub_pow_eq_sq_iff_of_legendreSym 7 6 (by decide) (by decide)
    (by decide) (by decide) (by decide) (by norm_num) x y z).mp h
  · exact hs
  · norm_num at hz
    have hlow : z ≤ 3 := by nlinarith
    interval_cases z <;> norm_num at hz
