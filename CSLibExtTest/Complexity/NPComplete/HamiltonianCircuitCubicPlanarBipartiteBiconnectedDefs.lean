/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnectedDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnected

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec, bitDecode_bitEncode]

/-- The complete graph `K₄`, listing each of its six edges once. -/
private abbrev k4 : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- `K₄` is the complete graph: any two distinct vertices are adjacent. -/
private theorem k4_adj (u v : Fin 4) : (Graph k4).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The drawing of `K₄` used below: a right triangle with a vertex inside. -/
private def k4Point : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)
  | 3 => (1, 1)

/-- In the drawing `k4Point`, an edge at `0` meets any different edge only at a shared end. -/
private theorem k4_segments_0 (w x y : Fin 4) (hvw : (0 : Fin 4) ≠ w) (hxy : x ≠ y)
    (hne : ({0, w} : Set (Fin 4)) ≠ {x, y}) :
    Segment (k4Point 0) (k4Point w) ∩ Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 0, k4Point w} : Set (ℝ × ℝ)) ∩ {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hvw
    | exact absurd rfl hxy
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (simp only [k4Point] at hp1 hp2 hq1 hq2
       simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In the drawing `k4Point`, an edge at `1` meets any different edge only at a shared end. -/
private theorem k4_segments_1 (w x y : Fin 4) (hvw : (1 : Fin 4) ≠ w) (hxy : x ≠ y)
    (hne : ({1, w} : Set (Fin 4)) ≠ {x, y}) :
    Segment (k4Point 1) (k4Point w) ∩ Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 1, k4Point w} : Set (ℝ × ℝ)) ∩ {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hvw
    | exact absurd rfl hxy
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (simp only [k4Point] at hp1 hp2 hq1 hq2
       simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In the drawing `k4Point`, an edge at `2` meets any different edge only at a shared end. -/
private theorem k4_segments_2 (w x y : Fin 4) (hvw : (2 : Fin 4) ≠ w) (hxy : x ≠ y)
    (hne : ({2, w} : Set (Fin 4)) ≠ {x, y}) :
    Segment (k4Point 2) (k4Point w) ∩ Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 2, k4Point w} : Set (ℝ × ℝ)) ∩ {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hvw
    | exact absurd rfl hxy
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (simp only [k4Point] at hp1 hp2 hq1 hq2
       simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- In the drawing `k4Point`, an edge at `3` meets any different edge only at a shared end. -/
private theorem k4_segments_3 (w x y : Fin 4) (hvw : (3 : Fin 4) ≠ w) (hxy : x ≠ y)
    (hne : ({3, w} : Set (Fin 4)) ≠ {x, y}) :
    Segment (k4Point 3) (k4Point w) ∩ Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 3, k4Point w} : Set (ℝ × ℝ)) ∩ {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  fin_cases w <;> fin_cases x <;> fin_cases y <;>
    first
    | exact absurd rfl hvw
    | exact absurd rfl hxy
    | exact absurd rfl hne
    | exact absurd (Set.pair_comm _ _) hne
    | (simp only [k4Point] at hp1 hp2 hq1 hq2
       simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
       first
       | (exfalso; linarith)
       | (refine ⟨?_, ?_⟩ <;>
           first
           | exact Or.inl (Prod.ext (by linarith) (by linarith))
           | exact Or.inr (Prod.ext (by linarith) (by linarith))))

/-- `K₄` is planar: in the drawing `k4Point`, two different edges meet only at a shared end. -/
private theorem k4_planar : (Graph k4).IsPlanar := by
  refine Or.inr ⟨k4Point, ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [k4Point, Prod.ext_iff]
  · intro v w hvw h
    have hne := (k4_adj v w).1 hvw
    fin_cases v <;> fin_cases w <;> simp_all [k4Point, Prod.ext_iff]
  · intro v w x y hvw hxy hne
    rw [k4_adj] at hvw hxy
    fin_cases v
    · exact k4_segments_0 w x y hvw hxy hne
    · exact k4_segments_1 w x y hvw hxy hne
    · exact k4_segments_2 w x y hvw hxy hne
    · exact k4_segments_3 w x y hvw hxy hne


open Classical in
/-- Every vertex of `K₄` has the three other vertices as neighbours. -/
private theorem k4_regular : (Graph k4).IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have : (Graph k4).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [mem_neighborFinset, k4_adj, eq_comm]
  rw [this]
  simp

/-- `K₄` is 2-connected: deleting at most one vertex leaves a complete graph with a vertex. -/
private theorem k4_vertexConnected : (Graph k4).IsVertexConnected 2 := by
  refine ⟨by simp, fun S hS => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    rw [Finset.eq_univ_of_forall h] at hS
    simp at hS
  have : Nonempty ((S : Set (Fin 4))ᶜ : Set (Fin 4)) := ⟨⟨v, by simpa using hv⟩⟩
  refine Connected.mk (fun a b => ?_)
  by_cases h : a = b
  · rw [h]
  · have hab : ((Graph k4).induce ((S : Set (Fin 4))ᶜ)).Adj a b :=
      (k4_adj a.1 b.1).2 fun h' => h (Subtype.ext h')
    exact hab.reachable

/-- `K₄` satisfies every clause but bipartiteness: a simple edge list, 2-connected, cubic and
planar. -/
private theorem k4_biconnectedCubicPlanar :
    HamiltonianCircuitCubicPlanarBiconnected.WellFormed k4 :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, k4_vertexConnected, k4_regular,
    k4_planar⟩

/-- `K₄` is not bipartite: two colors cannot separate the pairwise adjacent `0, 1, 2`. -/
private theorem k4_not_bipartite : ¬ (Graph k4).IsBipartite := by
  rintro ⟨c⟩
  have h01 := c.valid ((k4_adj 0 1).2 (by decide))
  have h12 := c.valid ((k4_adj 1 2).2 (by decide))
  have h02 := c.valid ((k4_adj 0 2).2 (by decide))
  generalize c 0 = a at h01 h02
  generalize c 1 = b at h01 h12
  generalize c 2 = d at h12 h02
  revert a b d
  decide

/-- `K₄` is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem k4_feasible : HamiltonianCycleUndirectedFeasible k4 := by
  refine ⟨by decide, fun _ => ⟨0, .cons ((k4_adj 0 1).2 (by decide)) (.cons ((k4_adj 1 2).2
    (by decide)) (.cons ((k4_adj 2 3).2 (by decide)) (.cons ((k4_adj 3 0).2 (by decide)) .nil))),
    ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

open Classical in
/-- Vertex `0` of the triangle has degree two, so the triangle is not cubic. -/
private theorem triangle_not_cubic : ¬ (Graph triangle).IsRegularOfDegree 3 := by
  intro h
  have h0 := h 0
  rw [← card_neighborFinset_eq_degree] at h0
  have : (Graph triangle).neighborFinset 0 = {1, 2} := by
    ext w
    rw [mem_neighborFinset]
    fin_cases w <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  rw [this] at h0
  simp at h0

/-- The decision problem rejects `K₄`, which is Hamiltonian, 2-connected, cubic and planar: only
the bipartite clause rejects it. -/
example : HamiltonianCircuitCubicPlanarBiconnected.WellFormed k4 ∧
    HamiltonianCycleUndirectedFeasible k4 ∧
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (bitEncode k4) = false := by
  have hw : ¬ WellFormed k4 := fun h => k4_not_bipartite h.2
  exact ⟨k4_biconnectedCubicPlanar, k4_feasible,
    by simp [hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec, bitDecode_bitEncode, hw]⟩

/-- It rejects the triangle, which is Hamiltonian but not cubic. -/
example : HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := fun h => triangle_not_cubic h.1.2.2.1
  exact ⟨triangle_feasible,
    by simp [hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has no vertex. -/
example : ¬ WellFormed (0, []) :=
  fun h => absurd h.1.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitCubicPlanarBipartiteBiconnectedDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitCubicPlanarBipartiteBiconnected
