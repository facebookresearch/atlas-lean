/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.HuberContaminationReach
import Mathlib.Tactic

open MathlibExt.Probability Finset
open scoped BigOperators

example :
    let C := fun x : ℝ => max (-1) (min 1 x)
    let fit := fun t : ℝ => ∃ z,(1-(1/4:ℝ))*C t+(1/4)*C (t-z)=0
    fit (1/3) ∧ ¬fit (1/2) := by
  intro C fit
  have h := (huber_contamination_reach (I := Unit) (fun _ => 1) (fun _ => 0)
    (by simp) (by simp) 0 0 le_rfl (by simp) 1 (1/4) zero_lt_one (by constructor <;> norm_num)).1
  constructor
  · have z := (h (1/3)).mpr (by norm_num); simpa [fit,C] using z
  · intro ok; have z := (h (1/2)).mp (by simpa [fit,C] using ok); norm_num at z
