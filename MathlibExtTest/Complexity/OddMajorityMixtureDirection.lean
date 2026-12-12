/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.OddMajorityMixtureDirection
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

open ProbabilityTheory Filter

example (m : ℕ) : binomTail (2*m+1) (m+1) (3/4) <
    binomTail (2*(m+1)+1) (m+1+1) (3/4) := by
  have h := (odd_majority_mixture_direction (I := Unit) (fun _ => 3/4) (fun _ => 1)
    (by intro i; constructor <;> norm_num) (by simp) (by simp)).2.1 m
  norm_num at h
  have pos : (0:ℝ) < (2*m+1).choose m := Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  apply sub_pos.mp; rw [h]; positivity
