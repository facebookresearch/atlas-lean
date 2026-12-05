/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnectedDefs

namespace MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingCyclePlanarBiconnectedDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingCycleFeasible i := by
  simp [dominatingCyclePlanarBiconnectedDec, bitDecode_bitEncode]

/-- A graph on two vertices has no cycle, since a cycle visits at least three vertices. -/
example : ¬ DominatingCycleFeasible ((2, [(0, 1)], 5) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨c, -, -⟩
  have h3 := c.isCycle.three_le_length
  have hle := c.isCycle.support_nodup.length_le_card
  simp [SimpleGraph.Walk.length_support] at hle
  omega

/-- The bound `0` is malformed. -/
example :
    dominatingCyclePlanarBiconnectedDec (bitEncode ((3, [], 0) : DominatingSet.DominatingSetInstance)) = false := by
  have hw : ¬ WellFormed ((3, [], 0) : DominatingSet.DominatingSetInstance) := fun h => absurd h.2.1 (by decide)
  simp [dominatingCyclePlanarBiconnectedDec, bitDecode_bitEncode, hw]

/-- A graph on one vertex is not `2`-vertex-connected, so it is malformed. -/
example : ¬ WellFormed ((1, [], 1) : DominatingSet.DominatingSetInstance) := by
  rintro ⟨-, -, -, h, -⟩
  simp at h

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingCyclePlanarBiconnectedDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingCyclePlanarBiconnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingCyclePlanarBiconnected
