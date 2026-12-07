/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.SubgraphIsomorphismDefs

namespace MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : SubgraphIsomorphismInstance) :
    subgraphIsomorphismDec (bitEncode i) = true ↔ WellFormed i ∧ SubgraphIsomorphismFeasible i := by
  simp [subgraphIsomorphismDec, bitDecode_bitEncode]

/-- A single edge embeds in a single edge. -/
example :
    subgraphIsomorphismDec (bitEncode ((2, [(0, 1)], 2, [(0, 1)]) : SubgraphIsomorphismInstance)) =
      true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, id, Function.injective_id,
    fun e he h1 h2 => by
      simp at he
      subst he
      simp [GraphHost, Cslib.Complexity.Karp.edgeGraph]⟩

/-- A single edge does not embed in a graph without edges. -/
example :
    WellFormed ((2, [], 2, [(0, 1)]) : SubgraphIsomorphismInstance) ∧
      subgraphIsomorphismDec (bitEncode ((2, [], 2, [(0, 1)]) : SubgraphIsomorphismInstance)) =
        false := by
  have hf : ¬ SubgraphIsomorphismFeasible ((2, [], 2, [(0, 1)]) : SubgraphIsomorphismInstance) := by
    rintro ⟨f, -, h⟩
    have := h (0, 1) (List.mem_singleton_self _) (by decide) (by decide)
    simp [GraphHost, Cslib.Complexity.Karp.edgeGraph] at this
  exact ⟨by unfold WellFormed; decide, by simp [subgraphIsomorphismDec, bitDecode_bitEncode, hf]⟩

/-- A self-loop in the pattern is malformed. -/
example :
    subgraphIsomorphismDec (bitEncode ((2, [(0, 1)], 2, [(1, 1)]) : SubgraphIsomorphismInstance)) =
      false := by
  have hw : ¬ WellFormed ((2, [(0, 1)], 2, [(1, 1)]) : SubgraphIsomorphismInstance) := by
    unfold WellFormed; decide
  simp [subgraphIsomorphismDec, bitDecode_bitEncode, hw]

/-- A host edge listed in both orientations is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 0, []) : SubgraphIsomorphismInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : subgraphIsomorphismDec [true] = false := by
  have h : bitDecode (α := SubgraphIsomorphismInstance) [true] = none := rfl
  simp [subgraphIsomorphismDec, h]

end MetaMathlibExt.Complexity.NPComplete.SubgraphIsomorphism
