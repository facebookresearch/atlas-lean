/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PerfectPhylogenyDefs

namespace MetaMathlibExt.Complexity.NPComplete.PerfectPhylogeny

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : PerfectPhylogenyInstance) :
    perfectPhylogenyDec (bitEncode i) = true ↔ WellFormed i ∧ PerfectPhylogenyFeasible i := by
  simp [perfectPhylogenyDec, bitDecode_bitEncode]

/-- The edgeless graph on one node is a tree. -/
private theorem bot_isTree : (⊥ : SimpleGraph (Fin 1)).IsTree :=
  ⟨SimpleGraph.Connected.mk fun u v => by rw [Subsingleton.elim u v],
    SimpleGraph.isAcyclic_bot⟩

/-- On one node every induced subgraph is preconnected. -/
private theorem one_preconnected (S : Set (Fin 1)) :
    ((⊥ : SimpleGraph (Fin 1)).induce S).Preconnected :=
  fun u v => by rw [Subsingleton.elim u v]

/-- The decision problem accepts one species with one character: a one-node tree. -/
example : perfectPhylogenyDec (bitEncode ((1, [[0]]) : PerfectPhylogenyInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, 1, ⊥, fun _ => 0, fun _ _ => 0,
    bot_isTree, fun s c => by
      obtain ⟨s, hs⟩ := s
      obtain ⟨c, hc⟩ := c
      obtain rfl : s = 0 := by have : s < 1 := hs; omega
      obtain rfl : c = 0 := by have : c < 1 := hc; omega
      rfl,
    fun _ c => ⟨⟨0, by decide⟩, by
      obtain ⟨c, hc⟩ := c
      obtain rfl : c = 0 := by have : c < 1 := hc; omega
      rfl⟩, fun _ _ => one_preconnected _⟩

/-- It rejects no species: with no character either, the conditions are vacuous on a one-node
tree, and only the requirement of a species rejects it. -/
example : PerfectPhylogenyFeasible ((0, []) : PerfectPhylogenyInstance) ∧
    perfectPhylogenyDec (bitEncode ((0, []) : PerfectPhylogenyInstance)) = false := by
  have hw : ¬ WellFormed ((0, []) : PerfectPhylogenyInstance) := by unfold WellFormed; decide
  exact ⟨⟨1, ⊥, fun s => s.elim0, fun _ c => c.elim0, bot_isTree, fun s => s.elim0,
    fun _ c => c.elim0, fun c => c.elim0⟩, by
    simp [perfectPhylogenyDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: a species with the wrong number of states. -/
example : ¬ WellFormed ((2, [[0]]) : PerfectPhylogenyInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : perfectPhylogenyDec [true] = false := by
  have h : bitDecode (α := PerfectPhylogenyInstance) [true] = none := rfl
  simp [perfectPhylogenyDec, h]

end MetaMathlibExt.Complexity.NPComplete.PerfectPhylogeny
