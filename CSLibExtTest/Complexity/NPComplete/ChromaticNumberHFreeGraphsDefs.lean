/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphsDefs
import Mathlib.Data.Fin.VecNotation

namespace MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs

open MetaMathlibExt.Complexity.NPComplete.GraphColoring
  (GraphColoringInstance Graph GraphColoringFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The forbidden graph used below: the triangle `K₃`. -/
private abbrev K3 : SimpleGraph (Fin 3) := ⊤

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example {h : ℕ} (H : SimpleGraph (Fin h)) (i : GraphColoringInstance) :
    chromaticNumberHFreeGraphsDec H (bitEncode i) = true ↔
      WellFormed H i ∧ GraphColoringFeasible i := by
  simp [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode]

/-- The 5-cycle `0 - 1 - 2 - 3 - 4 - 0` as an edge list. -/
private abbrev c5Edges : List (ℕ × ℕ) := [(0, 1), (1, 2), (2, 3), (3, 4), (0, 4)]

/-- The 5-cycle with bound `K`. -/
private abbrev c5 (K : ℕ) : GraphColoringInstance := (5, c5Edges, K)

set_option synthInstance.maxSize 1024 in
/-- No three vertices of the 5-cycle are pairwise adjacent. -/
private theorem c5_no_triangle : ∀ a b c : Fin 5,
    a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ c5Edges ∨ ((b : ℕ), (a : ℕ)) ∈ c5Edges) →
    a ≠ c ∧ (((a : ℕ), (c : ℕ)) ∈ c5Edges ∨ ((c : ℕ), (a : ℕ)) ∈ c5Edges) →
    b ≠ c ∧ (((b : ℕ), (c : ℕ)) ∈ c5Edges ∨ ((c : ℕ), (b : ℕ)) ∈ c5Edges) → False := by
  decide

/-- An induced triangle of a graph has three pairwise adjacent vertices. -/
private theorem triangle_adj {n : ℕ} {G : SimpleGraph (Fin n)} (e : K3 ↪g G) :
    G.Adj (e 0) (e 1) ∧ G.Adj (e 0) (e 2) ∧ G.Adj (e 1) (e 2) :=
  ⟨e.map_adj_iff.2 (by decide), e.map_adj_iff.2 (by decide), e.map_adj_iff.2 (by decide)⟩

/-- The 5-cycle has no triangle, induced or not. -/
private theorem c5_triangle_free (K : ℕ) : ¬ K3.IsIndContained (Graph (c5 K)) := by
  rintro ⟨e⟩
  obtain ⟨h01, h02, h12⟩ := triangle_adj e
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h01 h02 h12
  exact c5_no_triangle _ _ _ h01 h02 h12

/-- The 5-cycle is an odd cycle: two colors cannot alternate around it. -/
private theorem c5_infeasible : ¬ GraphColoringFeasible (c5 2) := by
  rintro ⟨c⟩
  have adj : ∀ a b : Fin 5, ((a : ℕ), (b : ℕ)) ∈ c5Edges → (Graph (c5 2)).Adj a b := fun a b h =>
    (SimpleGraph.fromRel_adj _ _ _).2 ⟨fun hab => by subst hab; revert h; revert a; decide,
      Or.inl h⟩
  have h01 := c.valid (adj 0 1 (by decide))
  have h12 := c.valid (adj 1 2 (by decide))
  have h23 := c.valid (adj 2 3 (by decide))
  have h34 := c.valid (adj 3 4 (by decide))
  have h04 := c.valid (adj 0 4 (by decide))
  have := (c 0).isLt; have := (c 1).isLt; have := (c 2).isLt; have := (c 3).isLt
  have := (c 4).isLt
  have : (c5 2).2.2 = 2 := rfl
  simp only [ne_eq, Fin.ext_iff] at h01 h12 h23 h34 h04
  omega

/-- Three colors suffice for the 5-cycle: `0, 1, 0, 1, 2` around it. -/
private theorem c5_three : GraphColoringFeasible (c5 3) := by
  refine ⟨SimpleGraph.Coloring.mk (![0, 1, 0, 1, 2] : Fin 5 → Fin 3) fun {u v} h => ?_⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  revert u v
  decide

/-- The 5-cycle is a well-formed triangle-free instance for every positive bound. -/
private theorem c5_wellFormed (K : ℕ) (hK : 0 < K) : WellFormed K3 (c5 K) :=
  ⟨⟨by dsimp only; decide, by dsimp only; decide⟩, hK, c5_triangle_free K⟩

/-- The decision problem for triangle-free graphs accepts the 5-cycle with three colors. -/
example : chromaticNumberHFreeGraphsDec K3 (bitEncode (c5 3)) = true := by
  simp [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode, c5_wellFormed 3 (by decide),
    c5_three]

/-- It rejects the 5-cycle with two colors, a well-formed instance. -/
example : WellFormed K3 (c5 2) ∧ chromaticNumberHFreeGraphsDec K3 (bitEncode (c5 2)) = false :=
  ⟨c5_wellFormed 2 (by decide), by
    simp [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode, c5_infeasible]⟩

/-- The triangle on `0, 1, 2`; bound `3`. -/
private abbrev triangle : GraphColoringInstance := (3, [(0, 1), (1, 2), (0, 2)], 3)

/-- The triangle is the complete graph on three vertices. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.top_adj]
  revert u v
  decide

/-- Malformed: the triangle itself, with three colors. It is 3-colorable, so the parent's checks
and the feasibility predicate accept it; containing `K₃` is what rejects it. -/
example : GraphColoring.WellFormed triangle ∧ GraphColoringFeasible triangle ∧
    chromaticNumberHFreeGraphsDec K3 (bitEncode triangle) = false := by
  have hw : ¬ WellFormed K3 triangle := fun h =>
    h.2.2 ⟨triangle_graph ▸ SimpleGraph.Embedding.refl⟩
  refine ⟨by unfold GraphColoring.WellFormed; decide, ?_, by
    simp [chromaticNumberHFreeGraphsDec, bitDecode_bitEncode, hw]⟩
  unfold GraphColoringFeasible
  rw [triangle_graph]
  exact (⊤ : SimpleGraph (Fin 3)).colorable_of_fintype

/-- The forbidden graph is a parameter: for `H` the single vertex every nonempty graph contains
`H`, so the 5-cycle is malformed for it. -/
example : ¬ WellFormed (⊥ : SimpleGraph (Fin 1)) (c5 3) := fun h =>
  h.2.2 ⟨⟨⟨fun _ => 0, fun a b _ => Subsingleton.elim a b⟩, fun {a b} => by
    simp [Subsingleton.elim a b]⟩⟩

/-- Malformed: the bound `0`. -/
example : ¬ WellFormed K3 (c5 0) := fun h => absurd h.2.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : chromaticNumberHFreeGraphsDec K3 [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [chromaticNumberHFreeGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.ChromaticNumberHFreeGraphs
