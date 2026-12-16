/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.P4BipartiteRecognitionDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.P4BipartiteRecognition

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : P4BipartiteRecognitionInstance) :
    p4BipartiteRecognitionDec (bitEncode i) = true ↔
      WellFormed i ∧ P4BipartiteRecognitionFeasible i := by
  simp [p4BipartiteRecognitionDec, bitDecode_bitEncode]

/-- A set of fewer than four vertices induces no `P₄`. -/
private theorem no_p4_of_card {n : ℕ} (G : SimpleGraph (Fin n)) (A : Set (Fin n)) [Fintype A]
    (h : Fintype.card A < 4) : ¬ (SimpleGraph.pathGraph 4).IsIndContained (G.induce A) := by
  rintro ⟨f⟩
  have := lt_of_le_of_lt (Fintype.card_le_of_injective f f.injective) (by convert h)
  simp at this

/-- The path `0 - 1 - 2 - 3`. -/
private abbrev p4 : P4BipartiteRecognitionInstance := (4, [(0, 1), (1, 2), (2, 3)])

/-- The graph of `p4` is the path graph on four vertices. -/
private theorem p4_graph : Graph p4 = SimpleGraph.pathGraph 4 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The path is an induced `P₄` of itself, so the split with everything on one side fails. -/
example : (SimpleGraph.pathGraph 4).IsIndContained (Graph p4) := by rw [p4_graph]

/-- Splitting the path into `{0, 1}` and `{2, 3}` leaves two vertices on each side, too few for
a `P₄`: the decision problem accepts. -/
example : p4BipartiteRecognitionDec (bitEncode p4) = true := by
  have hw : WellFormed p4 := by unfold WellFormed; decide
  have hf : P4BipartiteRecognitionFeasible p4 :=
    ⟨{v | (v : ℕ) < 2}, no_p4_of_card _ _ (by rw [Fintype.card_subtype]; decide),
      no_p4_of_card _ _ (by rw [Fintype.card_subtype]; decide)⟩
  simp [p4BipartiteRecognitionDec, bitDecode_bitEncode, hw, hf]

/-- A graph on three vertices is `P₄`-bipartite with all vertices on one side. -/
example : P4BipartiteRecognitionFeasible ((3, [(0, 1), (1, 2), (0, 2)]) :
    P4BipartiteRecognitionInstance) :=
  ⟨Set.univ, no_p4_of_card _ _ (by simp), no_p4_of_card _ _ (by simp)⟩

/-- An edge listed in both directions is malformed, although two vertices are `P₄`-bipartite. -/
example : P4BipartiteRecognitionFeasible ((2, [(0, 1), (1, 0)]) : P4BipartiteRecognitionInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)]) : P4BipartiteRecognitionInstance) :=
  ⟨⟨Set.univ, no_p4_of_card _ _ (by simp), no_p4_of_card _ _ (by simp)⟩,
    by unfold WellFormed; decide⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : p4BipartiteRecognitionDec [true] = false := by
  have h : bitDecode (α := P4BipartiteRecognitionInstance) [true] = none := rfl
  simp [p4BipartiteRecognitionDec, h]

end MetaMathlibExt.Complexity.NPComplete.P4BipartiteRecognition
