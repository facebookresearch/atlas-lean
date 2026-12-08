/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticNumberK33FreeDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberK33Free

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    chromaticNumberK33FreeDec (bitEncode i) = true ↔ WellFormed i ∧ GraphColoringFeasible i := by
  simp [chromaticNumberK33FreeDec, bitDecode_bitEncode]

/-- No graph on fewer than six vertices has a `K₃,₃` subdivision: the six branch vertices are
distinct. -/
private theorem no_k33_small {n : ℕ} (hn : n < 6) (G : SimpleGraph (Fin n)) :
    ¬ HasK33Subdivision G := by
  rintro ⟨a, b, -, hinj, -⟩
  have := Fintype.card_le_of_injective _ hinj
  simp only [Fintype.card_sum, Fintype.card_fin] at this
  omega

/-- The triangle on `0, 1, 2`; bound `K`. -/
private abbrev triangle (K : ℕ) : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle is the complete graph on three vertices. -/
private theorem triangle_graph (K : ℕ) : Graph (triangle K) = ⊤ := by
  show Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- The decision problem accepts the triangle with three colors. -/
example : chromaticNumberK33FreeDec (bitEncode (triangle 3)) = true := by
  have hw : WellFormed (triangle 3) :=
    ⟨by unfold GraphColoring.WellFormed; decide, by decide, no_k33_small (by decide) _⟩
  have hf : GraphColoringFeasible (triangle 3) := by
    unfold GraphColoringFeasible
    rw [triangle_graph]
    exact (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype.mono (by simp)
  simp [chromaticNumberK33FreeDec, bitDecode_bitEncode, hw, hf]

/-- It rejects the triangle with two colors: three pairwise adjacent vertices need three. -/
example : WellFormed (triangle 2) ∧ chromaticNumberK33FreeDec (bitEncode (triangle 2)) = false := by
  have hf : ¬ GraphColoringFeasible (triangle 2) := by
    unfold GraphColoringFeasible
    rw [triangle_graph]
    intro h
    exact h.cliqueFree (show 2 < 3 by decide) Finset.univ ⟨by simp, by simp⟩
  exact ⟨⟨by unfold GraphColoring.WellFormed; decide, by decide, no_k33_small (by decide) _⟩, by
    simp [chromaticNumberK33FreeDec, bitDecode_bitEncode, hf]⟩

/-- The complete bipartite graph `K₃,₃` on `0, 1, 2` and `3, 4, 5`; bound `2`. -/
private abbrev k33 : GraphColoringInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)], 2)

/-- `K₃,₃` is its own subdivision: its nine edges are paths without interior vertices. -/
private theorem k33_subdivision : HasK33Subdivision (Graph k33) := by
  have adj : ∀ i j : Fin 3, (Graph k33).Adj (Fin.castLE (by decide) i) (Fin.natAdd 3 j) := by
    intro i j
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    revert i j
    decide
  refine ⟨fun i => Fin.castLE (by decide) i, fun j => Fin.natAdd 3 j,
    fun i j => (adj i j).toWalk, ?_, fun i j => SimpleGraph.Walk.IsPath.mk' ?_,
    fun i j i' j' _ => by simp [SimpleGraph.InternallyDisjoint], fun i j k => by simp⟩
  · intro x y h
    rcases x with x | x <;> rcases y with y | y <;> simp [Fin.ext_iff] at h ⊢ <;> omega
  · simpa using (adj i j).ne

/-- Malformed: `K₃,₃` itself. It is bipartite, so two colors suffice and the feasibility
predicate alone accepts it; `WellFormed` rejects it for its `K₃,₃` subdivision. -/
example : GraphColoringFeasible k33 ∧ chromaticNumberK33FreeDec (bitEncode k33) = false := by
  have hw : ¬ WellFormed k33 := fun h => h.2.2 k33_subdivision
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => if (v : ℕ) < 3 then 0 else 1) fun {u v} h => ?_⟩, by
    simp [chromaticNumberK33FreeDec, bitDecode_bitEncode, hw]⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  revert u v
  decide

/-- Malformed: the bound `0`, and a self-loop. -/
example : ¬ WellFormed (triangle 0) ∧ ¬ WellFormed ((1, [(0, 0)], 1) : GraphColoringInstance) :=
  ⟨fun h => absurd h.2.1 (by decide),
    fun h => absurd h.1 (by unfold GraphColoring.WellFormed; decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticNumberK33FreeDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticNumberK33FreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberK33Free
