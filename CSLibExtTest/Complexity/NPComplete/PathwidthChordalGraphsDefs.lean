/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthChordalGraphsDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathwidthChordalGraphsInstance) :
    pathwidthChordalGraphsDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  simp [pathwidthChordalGraphsDec, bitDecode_bitEncode]

/-- With one bag holding every vertex, the bound `K ≥ n - 1` is feasible. -/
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

/-- The path `0 - 1 - 2` with bound `K`. -/
private abbrev p3 (K : ℕ) : PathwidthChordalGraphsInstance := (3, [(0, 1), (1, 2)], K)

/-- The bags `{0, 1}` and `{1, 2}` form a path decomposition of width `1` of the path. -/
private theorem p3_decomposition :
    IsPathDecomposition (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)])
      ![({0, 1} : Finset (Fin 3)), {1, 2}] := by
  refine ⟨by decide, ?_, by decide⟩
  simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The path has pathwidth `1`. -/
private theorem p3_feasible : PathwidthChordalGraphsFeasible (p3 1) :=
  ⟨2, ![({0, 1} : Finset (Fin 3)), {1, 2}], p3_decomposition, by decide⟩

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with bound `K`. -/
private abbrev c4 (K : ℕ) : PathwidthChordalGraphsInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (0, 3)], K)

/-- The bags `{0, 1, 2}` and `{0, 2, 3}` form a path decomposition of width `2` of the 4-cycle. -/
private theorem c4_feasible : PathwidthChordalGraphsFeasible (c4 2) := by
  refine ⟨2, ![({0, 1, 2} : Finset (Fin 4)), {0, 2, 3}], ⟨by decide, ?_, by decide⟩, by decide⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The 4-cycle is an induced 4-cycle of itself, so it is not chordal. -/
private theorem c4_not_chordal (K : ℕ) :
    (SimpleGraph.cycleGraph 4).IsIndContained (Graph (c4 K)) := by
  have key : ∀ a b : Fin 4,
      (Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (1, 2), (2, 3), (0, 3)]).Adj a b ↔
        (SimpleGraph.cycleGraph 4).Adj a b := by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.cycleGraph_adj]
    decide
  exact ⟨⟨⟨id, fun _ _ h => h⟩, fun {a b} => key a b⟩⟩

/-- A graph on three vertices has no induced cycle of length at least `4`. -/
private theorem tri_chordal (K : ℕ) :
    ∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph (tri K)) := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The path on three vertices has no induced cycle of length at least `4` either. -/
private theorem p3_chordal (K : ℕ) :
    ∀ k, 4 ≤ k → ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph (p3 K)) := by
  rintro k hk ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The path is chordal and has a decomposition of width `1`: the decision problem accepts the
bound `1`. -/
example : pathwidthChordalGraphsDec (bitEncode (p3 1)) = true := by
  have hw : WellFormed (p3 1) := ⟨by decide, p3_chordal 1, by decide⟩
  simp [pathwidthChordalGraphsDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The triangle is chordal, but its pathwidth is `2`: the well-formed bound `1` is rejected. -/
example : WellFormed (tri 1) ∧ pathwidthChordalGraphsDec (bitEncode (tri 1)) = false :=
  ⟨⟨by decide, tri_chordal 1, by decide⟩,
    by simp [pathwidthChordalGraphsDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The bound `2` suffices for the triangle: one bag holds all three vertices. -/
example : PathwidthChordalGraphsFeasible (tri 2) := feasible_of_le _ le_rfl

/-- The 4-cycle has pathwidth `2`, but it is an induced 4-cycle, so it is not chordal: the
decision problem rejects it. -/
example : PathwidthChordalGraphsFeasible (c4 2) ∧
    pathwidthChordalGraphsDec (bitEncode (c4 2)) = false := by
  have h : ¬ WellFormed (c4 2) := fun h => h.2.1 4 le_rfl (c4_not_chordal 2)
  exact ⟨c4_feasible, by simp [pathwidthChordalGraphsDec, bitDecode_bitEncode, h]⟩

/-- The bound must be positive: one vertex with the bound `0` is feasible but malformed. -/
example : PathwidthChordalGraphsFeasible ((1, [], 0) : PathwidthChordalGraphsInstance) ∧
    ¬ WellFormed ((1, [], 0) : PathwidthChordalGraphsInstance) :=
  ⟨feasible_of_le _ le_rfl, fun h => absurd h.2.2 (by decide)⟩

/-- An edge listed in both directions is malformed. -/
example : ¬ WellFormed ((2, [(0, 1), (1, 0)], 1) : PathwidthChordalGraphsInstance) := fun h =>
  absurd h.1 (by decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthChordalGraphsDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthChordalGraphsDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
