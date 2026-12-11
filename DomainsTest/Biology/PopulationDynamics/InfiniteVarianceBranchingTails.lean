/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.PopulationDynamics.InfiniteVarianceBranchingTails

@[expose] public section

open PopulationDynamics.InfiniteVarianceBranching Real

-- Deterministic diagnostic: for pi2 = 3/16 the correct length is 4, not 1.
example : deriv (deriv (fun x : ℝ => (1 + (1 / 4) * x) ^ (-2 : ℝ))) 0 / 2 = 3 / 16 :=
  (binary_profile_scale_iff _ _).2 (by norm_num)

example : deriv (deriv (fun x : ℝ => (1 + 1 * x) ^ (-2 : ℝ))) 0 / 2 ≠ 3 / 16 := by
  rw [ne_eq, binary_profile_scale_iff]
  norm_num

-- A grandchild is born only if both child indices exist at their respective parents.
example (m : Marks) (i j : ℕ) : born m [j, i] ↔ i < (m []).2.1 ∧ j < (m [i]).2.1 := by
  simp [born]

example (m : Marks) (i : ℕ) : displacement m [i] = (m []).2.2 (m []).1.toNNReal := by
  simp [displacement]
