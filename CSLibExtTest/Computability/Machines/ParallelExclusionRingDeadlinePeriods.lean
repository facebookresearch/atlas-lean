/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.ParallelExclusionRingDeadlinePeriods
public meta import CSLibExt.Computability.Machines.ParallelExclusionRingDeadlinePeriods

import Mathlib.Tactic
open RingDeadline

private def dense (i : ℤ) := 4 * (i / 3) + i % 3
example : roster 3 4 dense := by
  constructor <;> intro i <;> dsimp only [dense] <;> push_cast <;> omega

private def light (i : ℤ) := 3 * i
example : tick light (fun i => light i + 1) := by
  intro i; simp [light]; omega

example : ¬tick dense (fun i => dense i + 1) := by
  intro h; have no := (h 0).2.2; norm_num [dense] at no
