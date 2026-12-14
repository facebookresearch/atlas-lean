/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.Covering.MappingPointwiseWinding
import Mathlib.Tactic

noncomputable section
open Set Function Topology MappingLog

-- A single loop of functions can have different positive and negative windings on two pieces.
private def speeds : C(Bool, ℤ) := ⟨fun b ↦ if b then 2 else -1, continuous_of_discreteTopology⟩
example (f : C(Bool, UnitAddCircle)) :
    ((windingEquiv Bool f (.of (.mk (turn Bool f speeds)))).toAdd false = -1) ∧
    ((windingEquiv Bool f (.of (.mk (turn Bool f speeds)))).toAdd true = 2) := by
  rw [winding_turn]; exact ⟨rfl, rfl⟩

end
