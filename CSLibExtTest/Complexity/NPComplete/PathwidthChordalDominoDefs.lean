/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PathwidthChordalDominoDefs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.PathwidthChordalGraphs
  (PathwidthChordalGraphsInstance Graph IsPathDecomposition PathwidthChordalGraphsFeasible)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : PathwidthChordalGraphsInstance) :
    pathwidthChordalDominoDec (bitEncode i) = true ↔
      WellFormed i ∧ PathwidthChordalGraphsFeasible i := by
  simp [pathwidthChordalDominoDec, bitDecode_bitEncode]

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

/-- In a graph whose distinct vertices are all adjacent, the only maximal clique is the whole
vertex set, so each vertex lies in one maximal clique. -/
private theorem domino_of_complete (i : PathwidthChordalGraphsInstance)
    (h : ∀ u v : Fin i.1, u ≠ v → (Graph i).Adj u v) (v : Fin i.1) :
    {s : Set (Fin i.1) | Maximal (Graph i).IsClique s ∧ v ∈ s}.ncard ≤ 2 := by
  have hsub : {s : Set (Fin i.1) | Maximal (Graph i).IsClique s ∧ v ∈ s} ⊆ {Set.univ} :=
    fun s hs => hs.1.eq_of_subset (fun x _ y _ hxy => h x y hxy) (Set.subset_univ _)
  exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)

/-- The single edge `0 - 1` with bound `K`. -/
private abbrev edge (K : ℕ) : PathwidthChordalGraphsInstance := (2, [(0, 1)], K)

/-- The star with centre `0` and leaves `1, 2, 3`, with bound `K`. -/
private abbrev star (K : ℕ) : PathwidthChordalGraphsInstance := (4, [(0, 1), (0, 2), (0, 3)], K)

/-- Two vertices of the star are adjacent exactly when they differ and one is the centre. -/
private theorem star_adj (K : ℕ) (u v : Fin 4) :
    (Graph (star K)).Adj u v ↔ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  fin_cases u <;> fin_cases v <;> simp

/-- Each edge `{0, a}` of the star is a maximal clique: a third vertex would be a leaf adjacent
to the leaf `a`. -/
private theorem star_maximal (K : ℕ) (a : Fin 4) (ha : a ≠ 0) :
    Maximal (Graph (star K)).IsClique {0, a} := by
  refine ⟨fun x hx y hy hxy => ?_, fun t ht hsub x hx => ?_⟩
  · rw [star_adj]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_contra hne
    rw [not_or] at hne
    have := ht hx (hsub (by simp : a ∈ ({0, a} : Set (Fin 4)))) hne.2
    rw [star_adj] at this
    exact this.2.elim hne.1 (fun h => ha h)

/-- The bags `{0, 1}`, `{0, 2}`, `{0, 3}` decompose the star with width `1`. -/
private theorem star_feasible : PathwidthChordalGraphsFeasible (star 1) := by
  refine ⟨3, ![({0, 1} : Finset (Fin 4)), {0, 2}, {0, 3}], ⟨by decide, ?_, by decide⟩, by decide⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  decide

/-- The single edge is chordal, its only maximal clique is the whole graph, and its pathwidth is
`1`: the decision problem accepts the bound `1`. -/
example : pathwidthChordalDominoDec (bitEncode (edge 1)) = true := by
  have hadj : ∀ u v : Fin 2, u ≠ v → (Graph (edge 1)).Adj u v := fun u v huv => by
    simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  have hw : WellFormed (edge 1) :=
    ⟨⟨by decide, fun k hk ⟨f⟩ => by
      have := Fintype.card_le_of_injective f f.injective
      simp at this; omega, by decide⟩, domino_of_complete _ hadj⟩
  simp [pathwidthChordalDominoDec, bitDecode_bitEncode, hw, feasible_of_le (edge 1) le_rfl]

/-- The triangle is a well-formed chordal domino instance of pathwidth `2`: the bound `1` is
rejected. -/
example : WellFormed (tri 1) ∧ pathwidthChordalDominoDec (bitEncode (tri 1)) = false := by
  have hadj : ∀ u v : Fin 3, u ≠ v → (Graph (tri 1)).Adj u v := fun u v huv => by
    rw [show Graph (tri 1) = ⊤ from triEdges_top]; exact huv
  exact ⟨⟨⟨by decide, tri_chordal 1, by decide⟩, domino_of_complete _ hadj⟩,
    by simp [pathwidthChordalDominoDec, bitDecode_bitEncode, tri_not_feasible]⟩

/-- The centre of the star lies in the three maximal cliques `{0, 1}`, `{0, 2}`, `{0, 3}`, so the
star is not domino, although its pathwidth is `1`: the decision problem rejects it. -/
example : PathwidthChordalGraphsFeasible (star 1) ∧
    pathwidthChordalDominoDec (bitEncode (star 1)) = false := by
  have h : ¬ WellFormed (star 1) := by
    rintro ⟨-, hdom⟩
    have hsub : ({{0, 1}, {0, 2}, {0, 3}} : Set (Set (Fin 4))) ⊆
        {s : Set (Fin 4) | Maximal (Graph (star 1)).IsClique s ∧ 0 ∈ s} := by
      intro s hs
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hs
      rcases hs with rfl | rfl | rfl <;>
        exact ⟨star_maximal 1 _ (by decide), by simp⟩
    have h3 : ({{0, 1}, {0, 2}, {0, 3}} : Set (Set (Fin 4))).ncard = 3 := by
      rw [Set.ncard_eq_three]
      refine ⟨_, _, _, fun e => ?_, fun e => ?_, fun e => ?_, rfl⟩
      · simpa using congrArg (fun s : Set (Fin 4) => (1 : Fin 4) ∈ s) e
      · simpa using congrArg (fun s : Set (Fin 4) => (1 : Fin 4) ∈ s) e
      · simpa using congrArg (fun s : Set (Fin 4) => (2 : Fin 4) ∈ s) e
    have := (h3.symm.le.trans (Set.ncard_le_ncard hsub (Set.toFinite _))).trans (hdom 0)
    omega
  exact ⟨star_feasible, by simp [pathwidthChordalDominoDec, bitDecode_bitEncode, h]⟩

/-- The 4-cycle has pathwidth `2` but is not chordal: the decision problem rejects it. -/
example : PathwidthChordalGraphsFeasible (c4 2) ∧
    pathwidthChordalDominoDec (bitEncode (c4 2)) = false := by
  have h : ¬ WellFormed (c4 2) := fun h => h.1.2.1 4 le_rfl (c4_not_chordal 2)
  exact ⟨c4_feasible, by simp [pathwidthChordalDominoDec, bitDecode_bitEncode, h]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : pathwidthChordalDominoDec [true] = false := by
  have h : bitDecode (α := PathwidthChordalGraphsInstance) [true] = none := rfl
  simp [pathwidthChordalDominoDec, h]

end MetaMathlibExt.Complexity.NPComplete.PathwidthChordalDomino
