/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PegSolitaireOnGraphsDefs

namespace MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PegSolitaireOnGraphsInstance) :
    pegSolitaireOnGraphsDec (bitEncode i) = true ↔ WellFormed i ∧ PegSolitaireOnGraphsFeasible i := by
  simp [pegSolitaireOnGraphsDec, bitDecode_bitEncode]

/-- On the path `0 - 1 - 2` with the hole at `2`, the jump `0 → 1 → 2` leaves one peg. -/
example :
    pegSolitaireOnGraphsDec
        (bitEncode ((3, [(0, 1), (1, 2)]) : PegSolitaireOnGraphsInstance)) = true := by
  refine (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 2, {2}, .single ⟨0, 1, 2, ?_, ?_,
    by decide, by decide, by decide, by decide⟩, rfl⟩ <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Without edges no jump is possible, so two pegs remain from every initial hole. -/
example :
    WellFormed ((3, []) : PegSolitaireOnGraphsInstance) ∧
      pegSolitaireOnGraphsDec (bitEncode ((3, []) : PegSolitaireOnGraphsInstance)) = false := by
  have hf : ¬ PegSolitaireOnGraphsFeasible ((3, []) : PegSolitaireOnGraphsInstance) := by
    rintro ⟨s, Q, hQ, hcard⟩
    rcases Relation.ReflTransGen.cases_head hQ with rfl | ⟨P, ⟨x, y, z, hxy, -⟩, -⟩
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _)] at hcard
      simp at hcard
    · simp [Graph, Cslib.Complexity.Karp.edgeGraph] at hxy
  exact ⟨by unfold WellFormed; decide, by simp [pegSolitaireOnGraphsDec, bitDecode_bitEncode, hf]⟩

/-- An edge listed in both orientations is malformed. -/
example :
    pegSolitaireOnGraphsDec
        (bitEncode ((2, [(0, 1), (1, 0)]) : PegSolitaireOnGraphsInstance)) = false := by
  have hw : ¬ WellFormed ((2, [(0, 1), (1, 0)]) : PegSolitaireOnGraphsInstance) := by
    unfold WellFormed; decide
  simp [pegSolitaireOnGraphsDec, bitDecode_bitEncode, hw]

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)]) : PegSolitaireOnGraphsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : pegSolitaireOnGraphsDec [true] = false := by
  have h : bitDecode (α := PegSolitaireOnGraphsInstance) [true] = none := rfl
  simp [pegSolitaireOnGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PegSolitaireOnGraphs
