/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.BeatRandomBaseline
import Mathlib.Tactic.NormNum

open BooleanCube Finset
open scoped BigOperators

example {n : ℕ} (f : BoolCube n → ℝ) (deg : MultilinearDegreeLE n f 2)
    (pos : 0 < 𝔼 x, (f x - (𝔼 y, f y)) ^ 2) :
    1/324 ≤ 𝔼 x, if (𝔼 y, f y) < f x then (1:ℝ) else 0 := by
  have h := (beat_random_baseline f deg pos 1).1
  norm_num at h ⊢; exact h

#check local_constraints_beat_baseline
