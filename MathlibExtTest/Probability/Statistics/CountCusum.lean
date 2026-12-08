/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.CountCusum
import Mathlib.Tactic.NormNum

/-!
# Tests for the count CUSUM and EWMA statistics

Both statistics start at zero; the count CUSUM accumulates excess counts and is reset to zero by
counts below the reference value, and the EWMA mixes each new count with the previous value.
-/

namespace MathlibExtTest.Probability.Statistics.CountCusum

open MeasureTheory

example (k : ℝ) (y : ℕ → ℕ) : countCusum k 0 y = 0 := rfl

example (γ : ℝ) (y : ℕ → ℕ) : ewma γ 0 y = 0 := rfl

/-- Counts `3, 3` with reference value `1` accumulate `2 + 2`. -/
example : countCusum 1 2 (fun _ => 3) = 4 := by
  norm_num [countCusum]

/-- A count below the reference value resets the statistic to zero. -/
example : countCusum 5 1 (fun _ => 3) = 0 := by
  norm_num [countCusum]

/-- With `γ = 1/2`, counts `4, 4` give `2` and then `2 + 1`. -/
example : ewma (1 / 2) 2 (fun _ => 4) = 3 := by
  norm_num [ewma]

end MathlibExtTest.Probability.Statistics.CountCusum
