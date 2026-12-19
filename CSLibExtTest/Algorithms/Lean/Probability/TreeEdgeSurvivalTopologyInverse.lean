/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Algorithms.Lean.Probability.TreeEdgeSurvivalTopologyInverse
public meta import CSLibExt.Algorithms.Lean.Probability.TreeEdgeSurvivalTopologyInverse

open TreeSurvival
private def path : Bool → Finset Bool := fun b => if b then {true} else ∅
example : pair path (fun _ => (1/2 : ℚ)) false true=1/2 := by simp [pair,path]
