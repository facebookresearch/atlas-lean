/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.Matching.AssignmentRegretEndpoints
import Mathlib.Tactic

open MathlibExt.GameTheory.AssignmentRegretEndpoints

example : regret (fun _ _ : Bool => 5) (Equiv.refl _) = 0 := by simp [regret]
