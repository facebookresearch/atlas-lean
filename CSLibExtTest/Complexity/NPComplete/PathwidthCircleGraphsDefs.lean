/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthCircleGraphsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthCircleGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathwidthChordalGraphsInstance) :
    pathwidthCircleGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  simp [pathwidthCircleGraphsDec, bitDecode_bitEncode]

/-- One bag holding every vertex is a path decomposition, so a bound `K` with `n ≤ K + 1` is
feasible. -/
private theorem feasible_of_le (i : PathwidthChordalGraphsInstance) (h : i.1 ≤ i.2.2 + 1) :
    PathwidthChordalGraphsFeasible i :=
  ⟨1, fun _ => Finset.univ, ⟨fun _ => ⟨0, Finset.mem_univ _⟩,
    fun _ _ _ => ⟨0, Finset.mem_univ _, Finset.mem_univ _⟩,
    fun _ _ _ _ _ _ _ _ => Finset.mem_univ _⟩, fun _ => by simpa using h⟩

/-- The triangle on `0, 1, 2` with bound `K`. -/
private abbrev tri (K : ℕ) : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2), (0, 2)], K)

/-- The triangle's edge list spans the complete graph. -/
private theorem triEdges_top :
    Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)] = ⊤ := by
  ext u v
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- Three pairwise interleaving chords model the triangle. -/
private theorem triEdges_isCircleGraph :
    IsCircleGraph (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]) := by
  refine ⟨[(0, 3), (1, 4), (2, 5)], by decide, by decide, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  intro a b
  simp only [Equiv.refl_apply, DominatingSetCircleGraph.circleGraph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- With bags of at most two vertices, the triangle has no path decomposition: each edge needs
a bag of its own, and the middle one of the three bags misses the vertex the other two share. -/
private theorem tri_not_feasible : ¬ PathwidthChordalGraphsFeasible (tri 1) := by
  rintro ⟨r, X, ⟨-, hE, hC⟩, hcard⟩
  have hE' : ∀ u v : Fin 3, u ≠ v → ∃ t, u ∈ X t ∧ v ∈ X t := fun u v h =>
    hE u v (by rw [show Graph (tri 1) = ⊤ from triEdges_top]; exact h)
  have big : ∀ t, (0 : Fin 3) ∈ X t → (1 : Fin 3) ∈ X t → (2 : Fin 3) ∈ X t → False := by
    intro t h0 h1 h2
    have hs : (Finset.univ : Finset (Fin 3)) ⊆ X t := by
      intro x _
      fin_cases x <;> assumption
    have := (Finset.card_le_card hs).trans (hcard t)
    simp at this
  obtain ⟨a, ha0, ha1⟩ := hE' 0 1 (by decide)
  obtain ⟨b, hb0, hb2⟩ := hE' 0 2 (by decide)
  obtain ⟨c, hc1, hc2⟩ := hE' 1 2 (by decide)
  rcases le_total a b with h1 | h1 <;> rcases le_total b c with h2 | h2 <;>
    rcases le_total a c with h3 | h3 <;>
    first
    | exact big b hb0 (hC 1 a b c h1 h2 ha1 hc1) hb2
    | exact big b hb0 (hC 1 c b a h2 h1 hc1 ha1) hb2
    | exact big a ha0 ha1 (hC 2 b a c h1 h3 hb2 hc2)
    | exact big a ha0 ha1 (hC 2 c a b h3 h1 hc2 hb2)
    | exact big c (hC 0 a c b h3 h2 ha0 hb0) hc1 hc2
    | exact big c (hC 0 b c a h2 h3 hb0 ha0) hc1 hc2

/-- The triangle is a circle graph with pathwidth `2`: accepted with `K = 2`. -/
example : pathwidthCircleGraphsDec (bitEncode (tri 2)) = true := by
  have hw : WellFormed (tri 2) := ⟨by decide, triEdges_isCircleGraph, by decide⟩
  have hf : PathwidthChordalGraphsFeasible (tri 2) := feasible_of_le _ le_rfl
  simp [pathwidthCircleGraphsDec, bitDecode_bitEncode, hw, hf]

/-- The triangle is a well-formed circle graph instance, but its pathwidth exceeds `1`:
rejected with `K = 1`. -/
example : WellFormed (tri 1) ∧ pathwidthCircleGraphsDec (bitEncode (tri 1)) = false :=
  ⟨⟨by decide, triEdges_isCircleGraph, by decide⟩,
    by simp [pathwidthCircleGraphsDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The 4-cycle `0 - 1 - 2 - 3 - 0`, which is not chordal, with bound `3`. -/
private abbrev c4 : PathwidthChordalGraphsInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 3)

/-- The chords `(0, 3)`, `(2, 5)`, `(4, 7)`, `(1, 6)` model the 4-cycle: consecutive chords
interleave, and the two opposite pairs are disjoint or nested. -/
private theorem c4_isCircleGraph :
    IsCircleGraph (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]) := by
  refine ⟨[(0, 3), (2, 5), (4, 7), (1, 6)], by decide, by decide, ⟨⟨Equiv.refl _, ?_⟩⟩⟩
  intro a b
  simp only [Equiv.refl_apply, DominatingSetCircleGraph.circleGraph,
    Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases a <;> fin_cases b <;> decide

/-- The 4-cycle is a circle graph but not chordal, so this module accepts it where the chordal
parent's class would not. -/
example : pathwidthCircleGraphsDec (bitEncode c4) = true := by
  have hw : WellFormed c4 := ⟨by decide, c4_isCircleGraph, by decide⟩
  simp [pathwidthCircleGraphsDec, bitDecode_bitEncode, hw, feasible_of_le c4 le_rfl]

/-- The chord `(1, 4)` crosses `(0, 3)`, while the nested chord `(1, 2)` does not. -/
example : (DominatingSetCircleGraph.circleGraph [(0, 3), (1, 4)]).Adj 0 1 ∧
    ¬ (DominatingSetCircleGraph.circleGraph [(0, 3), (1, 2)]).Adj 0 1 := by
  simp [DominatingSetCircleGraph.circleGraph, SimpleGraph.fromRel_adj]

/-- A chord model whose two chords share an endpoint does not certify a circle graph: the
endpoints must be distinct. -/
example : ¬ ((([(0, 1), (1, 2)] : List (ℕ × ℕ)).flatMap fun c => [c.1, c.2]).Nodup) := by
  decide

/-- The one-vertex graph is a circle graph and one bag covers it, but `K = 0` is malformed. -/
example : IsCircleGraph (Graph ((1, [], 0) : PathwidthChordalGraphsInstance)) ∧
    PathwidthChordalGraphsFeasible ((1, [], 0) : PathwidthChordalGraphsInstance) ∧
    pathwidthCircleGraphsDec (bitEncode ((1, [], 0) : PathwidthChordalGraphsInstance)) =
      false := by
  have hc : IsCircleGraph (Graph ((1, [], 0) : PathwidthChordalGraphsInstance)) :=
    ⟨[(0, 1)], by decide, by decide, ⟨⟨Equiv.refl _, fun {a b} => by
      fin_cases a; fin_cases b
      simp [DominatingSetCircleGraph.circleGraph, Graph, Cslib.Complexity.Karp.edgeGraph]⟩⟩⟩
  have hw : ¬ WellFormed ((1, [], 0) : PathwidthChordalGraphsInstance) := fun h =>
    absurd h.2.2 (by decide)
  exact ⟨hc, feasible_of_le _ le_rfl, by simp [pathwidthCircleGraphsDec, bitDecode_bitEncode, hw]⟩

/-- A reversed copy of an edge is malformed, although one bag covers the graph. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) ∧
    PathwidthChordalGraphsFeasible ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) :=
  ⟨fun h => absurd h.1 (by decide), feasible_of_le _ le_rfl⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthCircleGraphsDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthCircleGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthCircleGraphs
