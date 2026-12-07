/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SingleSinkEdgeInstallationDefs

namespace MetaMathlibExt.Complexity.NPComplete.SingleSinkEdgeInstallation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SingleSinkEdgeInstallationInstance) :
    singleSinkEdgeInstallationDec (bitEncode i) = true ↔ WellFormed i ∧ SingleSinkEdgeInstallationFeasible i := by
  simp [singleSinkEdgeInstallationDec, bitDecode_bitEncode]

/-- A source that is the sink needs no edge and no cable. -/
example :
    singleSinkEdgeInstallationDec (bitEncode
      ((1, [], [(0, 1)], 0, [(1, 1)], 1) : SingleSinkEdgeInstallationInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed edgeEnds; decide, fun _ => [0],
    fun j => j.elim0, fun k => ⟨?_, rfl, by simp, by simp⟩, fun j => j.elim0, by simp⟩
  obtain ⟨k, hk⟩ := k
  obtain rfl : k = 0 := by simpa using hk
  rfl

/-- `UsesEdge` holds for an edge whose ends are consecutive on the path, in either order. -/
example : UsesEdge [0, 1, 2] 2 1 ∧ ¬ UsesEdge [0, 1, 2] 0 2 := by
  decide

/-- A source with demand `0`, and the bound `0`, are malformed. -/
example :
    singleSinkEdgeInstallationDec (bitEncode
      ((1, [], [(0, 0)], 0, [(1, 1)], 1) : SingleSinkEdgeInstallationInstance)) = false ∧
      ¬ WellFormed ((1, [], [(0, 1)], 0, [(1, 1)], 0) : SingleSinkEdgeInstallationInstance) := by
  have hw : ¬ WellFormed ((1, [], [(0, 0)], 0, [(1, 1)], 1) :
      SingleSinkEdgeInstallationInstance) := by
    unfold WellFormed edgeEnds; decide
  exact ⟨by simp [singleSinkEdgeInstallationDec, bitDecode_bitEncode, hw],
    by unfold WellFormed edgeEnds; decide⟩

/-- A cable type of capacity `0` is malformed. -/
example : ¬ WellFormed ((1, [], [(0, 1)], 0, [(0, 1)], 1) : SingleSinkEdgeInstallationInstance) := by
  unfold WellFormed edgeEnds; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : singleSinkEdgeInstallationDec [true] = false := by
  have h : bitDecode (α := SingleSinkEdgeInstallationInstance) [true] = none := rfl
  simp [singleSinkEdgeInstallationDec, h]

end MetaMathlibExt.Complexity.NPComplete.SingleSinkEdgeInstallation
