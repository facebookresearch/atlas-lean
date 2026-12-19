/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.SortedAssignmentDeficit
import Mathlib.Tactic

open MathlibExt.GameTheory.SortedAssignmentDeficit

example : value (fun _ : Bool => 0) (fun _ => 0) (fun _ : Unit => 7)
    (fun _ => {true}) (fun _ => {true}) true false = 0 := by simp [value]
