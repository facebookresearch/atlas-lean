/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Machines.JammedTapeExclusionTargetCuts
public meta import CSLibExt.Computability.Machines.JammedTapeExclusionTargetCuts

import Mathlib.Tactic
open TapeJam
private def h (i : ℕ) : ℤ := if i=0 then 0 else 1
example : ¬blocked h [(0,3)] 1 0 3 := by norm_num [blocked,h]
example : blocked h [(0,3)] 1 0 4 := by norm_num [blocked,h]
