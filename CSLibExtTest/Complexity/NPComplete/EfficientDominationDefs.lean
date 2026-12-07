/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.EfficientDominationDefs

namespace MetaMathlibExt.Complexity.NPComplete.EfficientDomination

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : EfficientDominationInstance) :
    efficientDominationDec (bitEncode i) = true ↔ WellFormed i ∧ EfficientDominationFeasible i := by
  simp [efficientDominationDec, bitDecode_bitEncode]

/-- A single vertex dominates itself exactly once. -/
example :
    efficientDominationDec (bitEncode ((1, []) : EfficientDominationInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Finset.univ, fun v =>
    ⟨0, ⟨Finset.mem_univ _, Or.inl (Subsingleton.elim _ _)⟩, fun u _ => Subsingleton.elim _ _⟩⟩

/-- In the edge `0 - 1`, the set of both vertices dominates each vertex twice. -/
example :
    ¬ ∃! u, u ∈ (Finset.univ : Finset (Fin 2)) ∧
      (u = 0 ∨ (Graph ((2, [(0, 1)]) : EfficientDominationInstance)).Adj u 0) := by
  rintro ⟨u, -, hu⟩
  have h0 := hu 0 ⟨Finset.mem_univ _, Or.inl rfl⟩
  have h1 := hu 1 ⟨Finset.mem_univ _, Or.inr (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])⟩
  exact absurd (h0.trans h1.symm) (by decide)

/-- A self-loop is malformed, although its graph, one vertex, is dominated. -/
example :
    efficientDominationDec (bitEncode ((1, [(0, 0)]) : EfficientDominationInstance)) = false := by
  have hw : ¬ WellFormed ((1, [(0, 0)]) : EfficientDominationInstance) := by
    unfold WellFormed; decide
  simp [efficientDominationDec, bitDecode_bitEncode, hw]

/-- A lone continuation bit is a truncated instance encoding. -/
example : efficientDominationDec [true] = false := by
  have h : bitDecode (α := EfficientDominationInstance) [true] = none := rfl
  simp [efficientDominationDec, h]

end MetaMathlibExt.Complexity.NPComplete.EfficientDomination
