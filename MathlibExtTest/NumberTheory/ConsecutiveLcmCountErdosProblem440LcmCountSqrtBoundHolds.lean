/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440LcmCountSqrtBoundHolds
import Mathlib.Tactic.IntervalCases

/-!
# Tests for the consecutive least common multiple bound

These examples apply
`MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted.lcmCountSqrtBound_holds`
to the positive integers and the positive even integers, and check their counts at positive
thresholds. The even sequence includes consecutive pairs with a nontrivial common factor.

Source: T. F. Bloom, Erdős Problems, Problem #440, https://www.erdosproblems.com/440.
P. Erdős and E. Szemerédi, Remarks on a problem of the American Mathematical Monthly,
Mat. Lapok (1980), 121–124.
-/

@[expose] public section

namespace MathlibExtTest.NumberTheory.ConsecutiveLcmCountErdosProblem440LcmCountSqrtBoundHolds

open MathlibExt.NumberTheory.ConsecutiveLcmCountErdosProblem440Wanted

example : ∃ C : ℝ, ∀ x : ℕ, (lcmCount (fun i => i + 1) x : ℝ) ≤ C * Real.sqrt x := by
  exact lcmCountSqrtBound_holds (fun i => i + 1) (by intro i j hij; change i + 1 < j + 1; omega)
    (fun i => by omega)

example : ∃ C : ℝ, ∀ x : ℕ,
    (lcmCount (fun i => 2 * (i + 1)) x : ℝ) ≤ C * Real.sqrt x := by
  exact lcmCountSqrtBound_holds (fun i => 2 * (i + 1))
    (by intro i j hij; change 2 * (i + 1) < 2 * (j + 1); omega)
    (fun i => by omega)

example : lcmCount (fun i => i + 1) 6 = 2 := by
  have hset : {i : ℕ | Nat.lcm (i + 1) (i + 1 + 1) ≤ 6} = ({0, 1} : Set ℕ) := by
    ext i
    change Nat.lcm (i + 1) (i + 1 + 1) ≤ 6 ↔ i = 0 ∨ i = 1
    constructor
    · intro hi
      have h := Nat.le_lcm_right (i + 1 + 1) (show 0 < i + 1 by omega)
      have hi' : i < 5 := by omega
      interval_cases i <;> norm_num [Nat.lcm] at *
    · intro hi
      rcases hi with rfl | rfl <;> norm_num [Nat.lcm]
  change {i : ℕ | Nat.lcm (i + 1) (i + 1 + 1) ≤ 6}.ncard = 2
  rw [hset]
  norm_num

example : lcmCount (fun i => 2 * (i + 1)) 12 = 2 := by
  have hset : {i : ℕ | Nat.lcm (2 * (i + 1)) (2 * (i + 1 + 1)) ≤ 12} =
      ({0, 1} : Set ℕ) := by
    ext i
    change Nat.lcm (2 * (i + 1)) (2 * (i + 1 + 1)) ≤ 12 ↔ i = 0 ∨ i = 1
    constructor
    · intro hi
      have h := Nat.le_lcm_right (2 * (i + 1 + 1)) (show 0 < 2 * (i + 1) by omega)
      have hi' : i < 5 := by omega
      interval_cases i <;> norm_num [Nat.lcm] at *
    · intro hi
      rcases hi with rfl | rfl <;> norm_num [Nat.lcm]
  change {i : ℕ | Nat.lcm (2 * (i + 1)) (2 * (i + 1 + 1)) ≤ 12}.ncard = 2
  rw [hset]
  norm_num

end MathlibExtTest.NumberTheory.ConsecutiveLcmCountErdosProblem440LcmCountSqrtBoundHolds
