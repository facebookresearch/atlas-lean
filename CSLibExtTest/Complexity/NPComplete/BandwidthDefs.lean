/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.BandwidthDefs
import Mathlib.Data.List.Permutation

namespace MetaMathlibExt.Complexity.NPComplete.Bandwidth

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : BandwidthInstance) :
    bandwidthDec (bitEncode i) = true ↔ WellFormed i ∧ BandwidthFeasible i := by
  simp [bandwidthDec, bitDecode_bitEncode]

/-- A single edge has bandwidth at most one in the natural ordering. -/
example : bandwidthDec (bitEncode ((2, [(0, 1)], 1) : BandwidthInstance)) = true := by
  have hw : WellFormed ((2, [(0, 1)], 1) : BandwidthInstance) := by unfold WellFormed; decide
  have hf : BandwidthFeasible ((2, [(0, 1)], 1) : BandwidthInstance) :=
    ⟨[0, 1], List.Perm.refl _, by decide⟩
  simp [bandwidthDec, bitDecode_bitEncode, hw, hf]

/-- The triangle has bandwidth `2`: in every ordering of its three vertices the first and the
last are adjacent, two positions apart. -/
example : WellFormed ((3, [(0, 1), (1, 2), (0, 2)], 1) : BandwidthInstance) ∧
    bandwidthDec (bitEncode ((3, [(0, 1), (1, 2), (0, 2)], 1) : BandwidthInstance)) = false := by
  have hf : ¬ BandwidthFeasible ((3, [(0, 1), (1, 2), (0, 2)], 1) : BandwidthInstance) := by
    rintro ⟨perm, hp, hK⟩
    have key : ∀ perm ∈ (List.range 3).permutations',
        ¬ ∀ e ∈ [(0, 1), (1, 2), (0, 2)], Nat.dist (perm.idxOf e.1) (perm.idxOf e.2) ≤ 1 := by
      decide
    exact key perm (List.mem_permutations'.2 hp) hK
  exact ⟨by unfold WellFormed; decide, by simp [bandwidthDec, bitDecode_bitEncode, hf]⟩

/-- A vertex missing from the ordering sits at the position `n` past its end (`idxOf`). -/
example : ([0, 1] : List ℕ).idxOf 5 = 2 := by decide

/-- The ordering must list each vertex once: `[0, 0]` is not an ordering of two vertices. -/
example : ¬ ([0, 0] : List ℕ).Perm (List.range 2) := by decide

/-- Malformed: the edge listed in both orientations. The natural ordering still has bandwidth
`1`, so the feasibility predicate alone accepts the instance; `WellFormed` rejects it. -/
example : BandwidthFeasible ((2, [(0, 1), (1, 0)], 1) : BandwidthInstance) ∧
    bandwidthDec (bitEncode ((2, [(0, 1), (1, 0)], 1) : BandwidthInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : BandwidthInstance) := by
    unfold WellFormed; decide
  exact ⟨⟨[0, 1], List.Perm.refl _, by decide⟩, by simp [bandwidthDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a self-loop, and an endpoint out of range. -/
example : ¬ WellFormed ((2, [(1, 1)], 1) : BandwidthInstance) ∧
    ¬ WellFormed ((2, [(0, 2)], 1) : BandwidthInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : bandwidthDec [true] = false := by
  have h : bitDecode (α := BandwidthInstance) [true] = none := rfl
  simp [bandwidthDec, h]

end MetaMathlibExt.Complexity.NPComplete.Bandwidth
