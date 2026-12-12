/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GameTheory.LinearLatencyOptimum

open MathlibExt.GameTheory.SelfishRouting

private def roads : RoutingInstance Bool Unit Bool where
  commodity _ := ()
  edges b := {b}
  latency _ x := 2 * x

-- Two identical parallel roads: a balanced flow costs no more than any feasible split.
example (g : Bool → ℝ) (hg : roads.IsFeasible (fun _ => 1) g) :
    roads.cost (fun _ => 1 / 2) ≤ roads.cost g := by
  apply RoutingInstance.IsWardrop.cost_le_of_zero_intercepts (a := fun _ => 2)
    (by norm_num) (fun _ _ _ => rfl) _ _ hg
  · intro p q _ _; cases p <;> cases q <;>
      simp [RoutingInstance.pathLatency, RoutingInstance.edgeFlow, roads] <;> decide
  · refine ⟨by norm_num, ?_⟩
    intro i; simp [roads]
