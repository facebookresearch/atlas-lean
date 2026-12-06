/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.DominatingSet

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : DominatingSetInstance) :
    dominatingSetDominationPerfectTriangleFreeDec (bitEncode i) = true ↔ WellFormed i ∧ DominatingSetFeasible i := by
  simp [dominatingSetDominationPerfectTriangleFreeDec, bitDecode_bitEncode]

/-- In a graph on at most one vertex every set is independent, so the smallest dominating sets
and the smallest independent dominating sets have the same size. -/
private theorem isDominationPerfect_one :
    IsDominationPerfect (Graph ((1, [], 1) : DominatingSetInstance)) := by
  intro U
  unfold SimpleGraph.dominationNumber SimpleGraph.indepDominationNumber
  congr 1
  ext k
  refine exists_congr fun S => and_congr_right fun _ => ?_
  exact ⟨fun h => ⟨fun a _ b _ hab => absurd (Subsingleton.elim a b) hab, h⟩, fun h => h.2⟩

/-- A single vertex is triangle-free and domination perfect, and it dominates itself. -/
example :
    dominatingSetDominationPerfectTriangleFreeDec
      (bitEncode ((1, [], 1) : DominatingSetInstance)) = true :=
  (dec_bitEncode _).2 ⟨⟨by unfold DominatingSet.WellFormed; decide, by decide, by decide,
    SimpleGraph.cliqueFree_of_card_lt (by simp), isDominationPerfect_one⟩,
    ⟨Finset.univ, by simp, fun v => Or.inl (Finset.mem_univ v)⟩⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : dominatingSetDominationPerfectTriangleFreeDec [true] = false := by
  have h : bitDecode (α := DominatingSetInstance) [true] = none := rfl
  simp [dominatingSetDominationPerfectTriangleFreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DominatingSetDominationPerfectTriangleFree
