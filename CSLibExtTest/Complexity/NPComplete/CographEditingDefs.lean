/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.CographEditingDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.CographEditing

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : CographEditingInstance) :
    cographEditingDec (bitEncode i) = true ↔ WellFormed i ∧ CographEditingFeasible i := by
  simp [cographEditingDec, bitDecode_bitEncode]

/-- A graph on two vertices contains no induced path on four vertices. -/
private theorem noP4_two (H : SimpleGraph (Fin 2)) : ¬ (SimpleGraph.pathGraph 4).IsIndContained H := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- The path `0 - 1 - 2 - 3` contains itself as an induced path on four vertices. -/
private theorem p4_path (H : SimpleGraph (Fin 4))
    (hH : ∀ a b, H.Adj a b ↔ (a : ℕ) + 1 = b ∨ (b : ℕ) + 1 = a) :
    (SimpleGraph.pathGraph 4).IsIndContained H :=
  ⟨⟨Function.Embedding.refl _, fun {a b} => by
    simp only [Function.Embedding.refl_apply, hH, SimpleGraph.pathGraph_adj]⟩⟩

/-- The path on four vertices, as an edge list, with the bound `K`. -/
private abbrev p4 (K : ℕ) : CographEditingInstance := (4, [(0, 1), (1, 2), (2, 3)], K)

/-- The single edge `0 - 1` is a cograph without editing anything. -/
example :
    cographEditingDec (bitEncode ((2, [(0, 1)], 0) : CographEditingInstance)) = true :=
  (dec_bitEncode _).2 ⟨by unfold WellFormed; decide, Graph _, by simp, noP4_two _⟩

/-- The path on four vertices is not a cograph, and the bound `0` allows no edit. -/
example : WellFormed (p4 0) ∧ cographEditingDec (bitEncode (p4 0)) = false := by
  have hf : ¬ CographEditingFeasible (p4 0) := by
    rintro ⟨H, hK, hc⟩
    have hK' : (symmDiff (Graph (p4 0)).edgeSet H.edgeSet).ncard ≤ 0 := hK
    have heq : ∀ e, e ∈ (Graph (p4 0)).edgeSet ↔ e ∈ H.edgeSet := by
      intro e
      by_contra h
      have hmem : e ∈ symmDiff (Graph (p4 0)).edgeSet H.edgeSet := by
        rw [Set.mem_symmDiff]
        tauto
      have := (Set.ncard_pos (Set.toFinite _)).2 ⟨e, hmem⟩
      omega
    apply hc
    apply p4_path
    intro a b
    rw [← SimpleGraph.mem_edgeSet, ← heq, SimpleGraph.mem_edgeSet]
    fin_cases a <;> fin_cases b <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  exact ⟨by unfold WellFormed; decide, by simp [cographEditingDec, bitDecode_bitEncode, hf]⟩

/-- A self-loop is malformed. -/
example : ¬ WellFormed ((2, [(1, 1)], 0) : CographEditingInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit is a truncated instance encoding. -/
example : cographEditingDec [true] = false := by
  have h : bitDecode (α := CographEditingInstance) [true] = none := rfl
  simp [cographEditingDec, h]

end MetaMathlibExt.Complexity.NPComplete.CographEditing
