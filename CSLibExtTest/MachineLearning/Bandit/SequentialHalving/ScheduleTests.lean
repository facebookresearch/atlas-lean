/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.SequentialHalving.Schedule

/-!
# Sequential halving schedule tests

The schedule for $k = 5$ arms (an odd number of arms): $R = 3$ phases, survivor counts
$5, 3, 2, 1$. With the budget $T = 30$ the phase lengths are $2, 3, 5$ and the phases use
$29 \le 30$ pulls. With the short budget $T = 10$ the first phase has length $0$, and with $T = 0$
no pull is made. For $k = 3$ arms and $T = 12$ the schedule uses the whole budget, and for a single
arm there is no phase.
-/

public section

namespace CSLibExtTest.MachineLearning.Bandit.SequentialHalving

open Finset Cslib.MachineLearning.Bandit.SequentialHalving

/-- $\lceil \log_2 2 \rceil = 1$. -/
theorem clog_two_two : Nat.clog 2 2 = 1 := by
  rw [Nat.clog_of_two_le Nat.one_lt_two le_rfl]
  simp [Nat.clog_one_right]

/-- $\lceil \log_2 3 \rceil = 2$. -/
theorem clog_two_three : Nat.clog 2 3 = 2 := by
  rw [Nat.clog_of_two_le Nat.one_lt_two (by decide)]
  simp [clog_two_two]

/-- Three arms need $R = 2$ phases. -/
theorem numPhases_three : numPhases 3 = 2 := clog_two_three

/-- Five arms need $R = 3$ phases. -/
theorem numPhases_five : numPhases 5 = 3 := by
  rw [numPhases, Nat.clog_of_two_le Nat.one_lt_two (by decide)]
  simp [clog_two_three]

/-- One arm needs no phase. -/
theorem numPhases_one : numPhases 1 = 0 := Nat.clog_one_right 2

/-- The survivor counts of five arms are $5, 3, 2, 1$. -/
example : survivorCount 5 0 = 5 ∧ survivorCount 5 1 = 3 ∧ survivorCount 5 2 = 2 ∧
    survivorCount 5 3 = 1 := by decide

/-- With $T = 30$, the phase lengths of five arms are $30 / 15 = 2$, $30 / 9 = 3$ (rounded down)
and $30 / 6 = 5$. -/
example : phaseLength 5 30 0 = 2 ∧ phaseLength 5 30 1 = 3 ∧ phaseLength 5 30 2 = 5 := by
  simp only [phaseLength, numPhases_five]
  decide

/-- With $T = 30$, five arms use $5 \cdot 2 + 3 \cdot 3 + 2 \cdot 5 = 29$ pulls. -/
theorem budgetUsed_five_thirty : budgetUsed 5 30 = 29 := by
  simp only [budgetUsed, phaseStart, phaseLength, numPhases_five, sum_range_succ, sum_range_zero]
  decide

/-- The stack offsets of five arms with $T = 30$: $b_1 = 2$, $b_2 = 5$, $b_3 = 10$. -/
example : stackOffset 5 30 1 = 2 ∧ stackOffset 5 30 2 = 5 ∧ stackOffset 5 30 3 = 10 := by
  simp only [stackOffset, phaseLength, numPhases_five, sum_range_succ, sum_range_zero]
  decide

/-- A short budget: with $T = 10$ the first phase of five arms has length $0$, and the phases use
$0 + 3 \cdot 1 + 2 \cdot 1 = 5$ pulls. -/
example : phaseLength 5 10 0 = 0 ∧ budgetUsed 5 10 = 5 := by
  simp only [budgetUsed, phaseStart, phaseLength, numPhases_five, sum_range_succ, sum_range_zero]
  decide

/-- With the budget $T = 0$, no pull is made. -/
example : budgetUsed 5 0 = 0 := by
  simp [budgetUsed, phaseStart, phaseLength]

/-- Three arms with $T = 12$: phase lengths $2$ and $3$, and all $3 \cdot 2 + 2 \cdot 3 = 12$
pulls are used. -/
theorem budgetUsed_three_twelve : budgetUsed 3 12 = 12 := by
  simp only [budgetUsed, phaseStart, phaseLength, numPhases_three, sum_range_succ, sum_range_zero]
  decide

/-- A single arm: no phase and no pull. -/
example (T : ℕ) : budgetUsed 1 T = 0 := by
  simp [budgetUsed, numPhases_one, phaseStart]

/-- Every survivor count of five arms is positive. -/
example (r : ℕ) : 0 < survivorCount 5 r := survivorCount_pos (by decide) r

/-- One arm of five survives the three phases. -/
example : survivorCount 5 (numPhases 5) = 1 := survivorCount_numPhases (by decide)

/-- The budget bound, for five arms and $T = 30$, where it is not attained. -/
example : budgetUsed 5 30 ≤ 30 ∧ budgetUsed 5 30 ≠ 30 :=
  ⟨budgetUsed_le 5 30, by rw [budgetUsed_five_thirty]; decide⟩

end CSLibExtTest.MachineLearning.Bandit.SequentialHalving
