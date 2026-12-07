/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.DivisibilityRunsDivRunLengthLeLog

/-!
# Tests for logarithmic divisibility-run length

A single constant bounds concrete positive and signed configurations with initial gcd two.
Both runs have nonzero initial tuples, and the next index fails the divisibility condition.

Source: Smirnov, *Finite Divisibility Runs Between Generalized Fibonacci and
Tribonacci Sequences*, INTEGERS 26 (2026), Article A122, Theorem 2
(`integers-2026-A122-thm-2`).
-/

namespace MathlibExtTest.NumberTheory.DivisibilityRunsDivRunLengthLeLog

open MetaMathlibExt

example : ∃ C : ℝ, 0 < C ∧ (3 : ℝ) ≤ C * Real.log 4 ∧ (4 : ℝ) ≤ C * Real.log 4 := by
  obtain ⟨C, hC, h⟩ := divRun_length_le_log
  refine ⟨C, hC, ?_, ?_⟩
  · exact h 4 (by decide) 2 2 2 2 4 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) 3 (by decide)
  · exact h 4 (by decide) (-2) (-2) 2 2 (-4) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) 4 (by decide)

example : IsDivRunUpTo 2 2 2 2 4 3 ∧ ¬ IsDivRunUpTo 2 2 2 2 4 4 := by decide

example : IsDivRunUpTo (-2) (-2) 2 2 (-4) 4 ∧ ¬ IsDivRunUpTo (-2) (-2) 2 2 (-4) 5 := by
  decide

end MathlibExtTest.NumberTheory.DivisibilityRunsDivRunLengthLeLog
