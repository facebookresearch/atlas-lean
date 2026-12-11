/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.ParallelLevyWalkSearch

open ParallelLevyWalk

-- A radius-two diagonal has two direct paths; the endpoint is the same, the first visit differs.
example : directTrace 1 0 1 (fun _ => false) = [(1, 0), (1, 1)] := by decide
example : directTrace 1 0 1 (fun _ => true) = [(0, 1), (1, 1)] := by decide
example : directTrace 1 1 1 (fun _ => true) = [(-1, 0), (-1, 1)] := by decide
example : directTrace 2 3 0 (fun _ => true) = [(0, -1), (0, -2), (0, -3)] := by decide

example (a : ℝ) (z : ℤ × ℤ) (t : ℕ) : parallelMiss a z t 0 = 1 := by
  simp [parallelMiss_eq]

example (a : ℝ) (z : ℤ × ℤ) (t : ℕ) (p : ℝ) (h : p ≤ hitBy a z t) :
    parallelMiss a z t 2 ≤ Real.exp (-(2 * p)) := by
  simpa using parallelMiss_le_of_hitBy_ge a z t 2 h
