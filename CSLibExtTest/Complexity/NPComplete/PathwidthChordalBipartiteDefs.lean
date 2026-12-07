/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthChordalBipartiteDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph IsPathDecomposition PathwidthChordalGraphsFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathwidthChordalGraphsInstance) :
    pathwidthChordalBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  simp [pathwidthChordalBipartiteDec, bitDecode_bitEncode]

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

/-- A set with two distinct elements and at most two elements holds no third element. -/
private theorem not_mem_of_card_le_two {s : Finset (Fin 4)} {x y z : Fin 4} (hx : x ∈ s)
    (hy : y ∈ s) (hc : s.card ≤ 2) (hxy : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y) : z ∉ s := by
  intro hz
  have hsub : ({x, y, z} : Finset (Fin 4)) ⊆ s := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have := (Finset.card_le_card hsub).trans hc
  rw [Finset.card_insert_of_notMem (by simp [hxy, Ne.symm hzx]),
    Finset.card_insert_of_notMem (by simp [Ne.symm hzy]), Finset.card_singleton] at this
  omega

/-- The 4-cycle has pathwidth `2`: with bags of two vertices, each edge has a bag equal to it,
and in any order of the four edge bags some vertex has its two bags apart, with a bag missing
it in between. -/
private theorem c4_not_feasible : ¬ PathwidthChordalGraphsFeasible (c4 1) := by
  rintro ⟨r, X, ⟨-, hE, hC⟩, hcard⟩
  have hc : ∀ t, (X t).card ≤ 2 := hcard
  obtain ⟨a, ha0, ha1⟩ := hE 0 1 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨b, hb1, hb2⟩ := hE 1 2 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨c, hc2, hc3⟩ := hE 2 3 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  obtain ⟨d, hd0, hd3⟩ := hE 0 3 (by simp [Graph, Cslib.Complexity.Karp.edgeGraph])
  have n0b := not_mem_of_card_le_two hb1 hb2 (hc b) (by decide) (z := 0) (by decide) (by decide)
  have n0c := not_mem_of_card_le_two hc2 hc3 (hc c) (by decide) (z := 0) (by decide) (by decide)
  have n1c := not_mem_of_card_le_two hc2 hc3 (hc c) (by decide) (z := 1) (by decide) (by decide)
  have n1d := not_mem_of_card_le_two hd0 hd3 (hc d) (by decide) (z := 1) (by decide) (by decide)
  have n2a := not_mem_of_card_le_two ha0 ha1 (hc a) (by decide) (z := 2) (by decide) (by decide)
  have n3a := not_mem_of_card_le_two ha0 ha1 (hc a) (by decide) (z := 3) (by decide) (by decide)
  rcases le_total a b with h1 | h1 <;> rcases le_total a c with h2 | h2 <;>
    rcases le_total a d with h3 | h3 <;> rcases le_total b c with h4 | h4 <;>
    rcases le_total b d with h5 | h5 <;> rcases le_total c d with h6 | h6 <;>
    first
    | exact n0b (hC 0 a b d ‹_› ‹_› ha0 hd0)
    | exact n0b (hC 0 d b a ‹_› ‹_› hd0 ha0)
    | exact n0c (hC 0 a c d ‹_› ‹_› ha0 hd0)
    | exact n0c (hC 0 d c a ‹_› ‹_› hd0 ha0)
    | exact n1c (hC 1 a c b ‹_› ‹_› ha1 hb1)
    | exact n1c (hC 1 b c a ‹_› ‹_› hb1 ha1)
    | exact n1d (hC 1 a d b ‹_› ‹_› ha1 hb1)
    | exact n1d (hC 1 b d a ‹_› ‹_› hb1 ha1)
    | exact n2a (hC 2 b a c ‹_› ‹_› hb2 hc2)
    | exact n2a (hC 2 c a b ‹_› ‹_› hc2 hb2)
    | exact n3a (hC 3 c a d ‹_› ‹_› hc3 hd3)
    | exact n3a (hC 3 d a c ‹_› ‹_› hd3 hc3)

/-- A 2-coloring by parity shows a graph bipartite when every listed edge joins vertices of
different parity. -/
private theorem isBipartite_of_parity (i : PathwidthChordalGraphsInstance)
    (h : ∀ u v : Fin i.1, (Graph i).Adj u v → (u : ℕ) % 2 ≠ (v : ℕ) % 2) : (Graph i).IsBipartite :=
  ⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ two_pos⟩) fun {u v} huv e =>
    h u v huv (congrArg Fin.val e)⟩

/-- The path is bipartite. -/
private theorem p3_bipartite (K : ℕ) : (Graph (p3 K)).IsBipartite :=
  isBipartite_of_parity _ fun u v h => by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all

/-- The 4-cycle is bipartite. -/
private theorem c4_bipartite (K : ℕ) : (Graph (c4 K)).IsBipartite :=
  isBipartite_of_parity _ fun u v h => by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all

/-- The triangle is not bipartite: two colors leave no room for three adjacent vertices. -/
private theorem tri_not_bipartite (K : ℕ) : ¬ (Graph (tri K)).IsBipartite := fun h => by
  have hc : (Graph (tri K)).CliqueFree 3 := h.cliqueFree (by decide)
  rw [show Graph (tri K) = ⊤ from triEdges_top] at hc
  exact hc Finset.univ ⟨fun x _ y _ hxy => (SimpleGraph.top_adj x y).2 hxy, by simp⟩

/-- A graph on `n` vertices has no induced cycle longer than `n`. -/
private theorem no_long_cycle (i : PathwidthChordalGraphsInstance) (k : ℕ) (hk : i.1 < k) :
    ¬ (SimpleGraph.cycleGraph k).IsIndContained (Graph i) := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this
  omega

/-- The 6-cycle `0 - 1 - 2 - 3 - 4 - 5 - 0` with bound `K`. -/
private abbrev c6 (K : ℕ) : PathwidthChordalGraphsInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)], K)

/-- The 6-cycle is an induced 6-cycle of itself. -/
private theorem c6_induced (K : ℕ) :
    (SimpleGraph.cycleGraph 6).IsIndContained (Graph (c6 K)) := by
  have key : ∀ a b : Fin 6,
      (Cslib.Complexity.Karp.edgeGraph 6
        [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]).Adj a b ↔
        (SimpleGraph.cycleGraph 6).Adj a b := by
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.cycleGraph_adj]
    decide
  exact ⟨⟨⟨id, fun _ _ h => h⟩, fun {a b} => key a b⟩⟩

/-- The bags `{0, 1, 5}`, `{1, 2, 5}`, `{2, 4, 5}`, `{2, 3, 4}` decompose the 6-cycle with width
`2`. -/
private theorem c6_feasible : PathwidthChordalGraphsFeasible (c6 2) := by
  refine ⟨4, ![({0, 1, 5} : Finset (Fin 6)), {1, 2, 5}, {2, 4, 5}, {2, 3, 4}],
    ⟨by decide, ?_, by decide⟩, by decide⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The 6-cycle is bipartite. -/
private theorem c6_bipartite (K : ℕ) : (Graph (c6 K)).IsBipartite :=
  isBipartite_of_parity _ fun u v h => by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all

/-- The path is chordal bipartite with a decomposition of width `1`: the decision problem accepts
the bound `1`. -/
example : pathwidthChordalBipartiteDec (bitEncode (p3 1)) = true := by
  have hw : WellFormed (p3 1) :=
    ⟨by decide, p3_bipartite 1, fun k hk => no_long_cycle _ k (by simp; omega), by decide⟩
  simp [pathwidthChordalBipartiteDec, bitDecode_bitEncode, hw, p3_feasible]

/-- An induced 4-cycle is allowed in a chordal bipartite graph (only cycles of length at least
`6` are excluded), but its pathwidth is `2`: the well-formed bound `1` is rejected. -/
example : WellFormed (c4 1) ∧ pathwidthChordalBipartiteDec (bitEncode (c4 1)) = false :=
  ⟨⟨by decide, c4_bipartite 1, fun k hk => no_long_cycle _ k (by simp; omega), by decide⟩,
    by simp [pathwidthChordalBipartiteDec, bitDecode_bitEncode, c4_not_feasible]⟩

/-- The 6-cycle is bipartite with pathwidth `2`, but it is an induced 6-cycle: the decision
problem rejects the bound `2`. -/
example : (Graph (c6 2)).IsBipartite ∧ PathwidthChordalGraphsFeasible (c6 2) ∧
    pathwidthChordalBipartiteDec (bitEncode (c6 2)) = false := by
  have h : ¬ WellFormed (c6 2) := fun h => h.2.2.1 6 le_rfl (c6_induced 2)
  exact ⟨c6_bipartite 2, c6_feasible,
    by simp [pathwidthChordalBipartiteDec, bitDecode_bitEncode, h]⟩

/-- The triangle has pathwidth `2`, but it is not bipartite: the decision problem rejects it. -/
example : PathwidthChordalGraphsFeasible (tri 2) ∧
    pathwidthChordalBipartiteDec (bitEncode (tri 2)) = false := by
  have h : ¬ WellFormed (tri 2) := fun h => tri_not_bipartite 2 h.2.1
  exact ⟨feasible_of_le _ le_rfl, by simp [pathwidthChordalBipartiteDec, bitDecode_bitEncode, h]⟩

/-- The bound must be positive: one vertex with the bound `0` is feasible but malformed. -/
example : PathwidthChordalGraphsFeasible ((1, [], 0) : PathwidthChordalGraphsInstance) ∧
    ¬ WellFormed ((1, [], 0) : PathwidthChordalGraphsInstance) :=
  ⟨feasible_of_le _ le_rfl, fun h => absurd h.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthChordalBipartiteDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthChordalBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalBipartite
