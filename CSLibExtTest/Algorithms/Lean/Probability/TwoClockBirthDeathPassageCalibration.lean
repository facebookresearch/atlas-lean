/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TwoClockBirthDeathPassageCalibration
public meta import CSLibExt.Algorithms.Lean.Probability.TwoClockBirthDeathPassageCalibration

import Mathlib.Tactic
open PassClock
private def U (i : Nat) : ℚ := i+1
private def V (i : Nat) : ℚ := if i=0 then 3 else if i=1 then 2 else 1
-- Both clocks fit with no holding on either site, or with a different scale and no hold at zero.
example : fit 2 U V (1/2) (1/2) (fun _ => 1/2) (fun _ => 1/2) := by
  refine ⟨by norm_num,by norm_num,?_⟩; intro i h; interval_cases i <;> norm_num [U,V]
example : fit 2 U V (3/5) (1/3) (fun i => if i=0 then 8/15 else 7/15)
    (fun i => if i=0 then 7/15 else 2/5) := by
  refine ⟨by norm_num,by norm_num,?_⟩; intro i h; interval_cases i <;> norm_num [U,V]
