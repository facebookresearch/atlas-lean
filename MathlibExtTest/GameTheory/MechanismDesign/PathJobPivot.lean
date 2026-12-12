/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.MechanismDesign.PathJobPivot
import Mathlib.Tactic

/-! # Threshold ties, realized charges, and boundary cases on a path

Source: Anna R. Karlin and Yuval Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), authors' version of December 13, 2016, Exercise 15.3, p. 285, and (15.2), p. 269. The concrete schedules, payments, tie comparisons and unilateral changes below are computed and proved here. -/

open MathlibExt.GameTheory.PathJobs

-- The strict center wins in both implementations. Removing it frees both neighbors, and
-- the sum five is the actual pivot charge, not the winning job's own bid of seven.
example : let b : List ℝ := [2, 7, 3]
    linkMask [] b = [false, true, false] ∧ select false b = [false, true, false] ∧
    worth b (select false b) = 7 ∧ message [2] + message [3] = 5 ∧
    worth [2] (select false [2]) + worth [3] (select false [3]) -
      (worth [2] [false] + worth [3] [false]) = 5 := by
  norm_num [linkMask, select, message, worth]

-- Equal threshold, unequal actual schedules: the center's backtracked win yields zero
-- utility at value five. Its strict incoming-link test fails in the printed protocol.
example : let b : List ℝ := [2, 5, 3]
    linkMask [] b = [true, false, false] ∧ select false b = [false, true, false] ∧
    worth b (linkMask [] b) = 2 ∧ worth b (select false b) = 5 ∧
    (5 : ℝ) - (message [2] + message [3]) = 0 := by
  norm_num [linkMask, select, message, worth]

-- A tie at the first job is weak and a tie at the final job is strict; the absence of an
-- edge is not implemented by requiring a strictly positive bid on a nonexistent edge.
example : linkMask [] [4, 4] = [true, false] ∧ select false [4, 4] = [false, true] ∧
    linkMask [] [0] = [true] ∧ select false [0] = [false] ∧ select false [] = [] := by
  norm_num [linkMask, select, message]

-- For value six and reports just on either side of its threshold, the center either wins
-- and earns one or loses and earns zero. Charging even a losing bidder would fail this test.
example : let U := fun (x : ℝ) => if (linkMask [] [2, x, 3])[1]?.getD false then
      (6 : ℝ) - (message [2] + message [3]) else 0
    U 6 = 1 ∧ U (9 / 2) = 0 ∧ U 5 = 0 ∧ U (11 / 2) = 1 := by
  norm_num [linkMask, message]

-- Rerun both passes: changing the center's forward message changes the right agent's reply.
-- The rival uses no private side information: it returns the message it actually received.
example : let left := [((fun _ : ℝ => (0 : ℝ)), (fun _ _ : ℝ => (0 : ℝ)))]
    let right := [((fun _ : ℝ => (0 : ℝ)), (fun y _ : ℝ => y))]
    backward right 2 = 2 ∧ backward right 1 = 1 ∧
    protocolPay left right 2 ((fun a => max (2 - a) 0), (fun _ b => max (2 - b) 0)) = 0 ∧
    protocolPay left right 2 ((fun _ => 1), (fun _ _ => 1)) = 1 := by
  norm_num [backward, forward, phaseUtility, protocolPay]

-- The lost welfare does not stay bounded by the size-two counterexample: with twelve
-- unit bids only one unit clears, whereas six units are attainable and optimal.
example : let b := List.replicate 12 (1 : ℝ)
    worth b (linkMask [] b) = 1 ∧ IsGreatest {z : ℝ | ∃ m, Feasible b false m ∧ worth b m = z} 6 := by
  have h := (tied_path_gap.2 5).2
  norm_num at h; exact h
