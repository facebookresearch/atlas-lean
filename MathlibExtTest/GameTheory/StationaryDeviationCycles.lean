/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.StationaryDeviationCycles
import Mathlib.Tactic

open MathlibExt.GameTheory.StationaryDeviationCycles

example : Feasible (fun _ => 2) (fun _ => 1) (fun _ => 0) := by
  exact ⟨fun _ => by norm_num, 1, by simp⟩
