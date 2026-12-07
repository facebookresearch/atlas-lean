/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartiteDefs

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite

open SimpleGraph
open HamiltonianCycleUndirected (HamiltonianCycleUndirectedInstance Graph
  HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitThreeConnectedCubicBipartiteDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, bitDecode_bitEncode]

/-- The complete bipartite graph `K₃,₃` with sides `0, 1, 2` and `3, 4, 5`. -/
private abbrev k33 : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 3), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 3), (2, 4), (2, 5)])

/-- The complete graph `K₄`. -/
private abbrev k4 : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)])

/-- Two vertices of `K₃,₃` are adjacent exactly when they lie on different sides. -/
private theorem k33_adj (u v : Fin 6) :
    (Graph k33).Adj u v ↔ ((u : ℕ) < 3 ∧ 3 ≤ (v : ℕ)) ∨ ((v : ℕ) < 3 ∧ 3 ≤ (u : ℕ)) := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- `K₄` is the complete graph: any two distinct vertices are adjacent. -/
private theorem k4_adj (u v : Fin 4) : (Graph k4).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- `K₃,₃` is 3-connected: deleting at most two vertices leaves a vertex on each side, through
which any two remaining vertices on the same side are joined. -/
private theorem k33_vertexConnected : (Graph k33).IsVertexConnected 3 := by
  refine ⟨by simp, fun S hS => ?_⟩
  have side : ∀ T : Finset (Fin 6), T.card = 3 → ∃ v ∈ T, v ∉ S := by
    intro T hT
    by_contra h
    simp only [not_exists, not_and, not_not] at h
    have := Finset.card_le_card (show T ⊆ S from h)
    omega
  obtain ⟨a, haA, haS⟩ := side {0, 1, 2} rfl
  obtain ⟨b, hbB, hbS⟩ := side {3, 4, 5} rfl
  have ha : (a : ℕ) < 3 := by simp at haA; rcases haA with rfl | rfl | rfl <;> decide
  have hb : 3 ≤ (b : ℕ) := by simp at hbB; rcases hbB with rfl | rfl | rfl <;> decide
  have : Nonempty ((S : Set (Fin 6))ᶜ : Set (Fin 6)) := ⟨⟨a, by simpa using haS⟩⟩
  have adj : ∀ x y : ((S : Set (Fin 6))ᶜ : Set (Fin 6)),
      (((x : Fin 6) : ℕ) < 3 ∧ 3 ≤ ((y : Fin 6) : ℕ)) ∨
        (((y : Fin 6) : ℕ) < 3 ∧ 3 ≤ ((x : Fin 6) : ℕ)) →
      ((Graph k33).induce ((S : Set (Fin 6))ᶜ)).Reachable x y :=
    fun x y h => Adj.reachable (G := (Graph k33).induce _) ((k33_adj x.1 y.1).2 h)
  let a' : ((S : Set (Fin 6))ᶜ : Set (Fin 6)) := ⟨a, by simpa using haS⟩
  let b' : ((S : Set (Fin 6))ᶜ : Set (Fin 6)) := ⟨b, by simpa using hbS⟩
  refine Connected.mk fun x y => ?_
  by_cases hx : ((x : Fin 6) : ℕ) < 3 <;> by_cases hy : ((y : Fin 6) : ℕ) < 3
  · exact (adj x b' (Or.inl ⟨hx, hb⟩)).trans (adj b' y (Or.inr ⟨hy, hb⟩))
  · exact adj x y (Or.inl ⟨hx, by omega⟩)
  · exact adj x y (Or.inr ⟨hy, by omega⟩)
  · exact (adj x a' (Or.inr ⟨ha, by omega⟩)).trans (adj a' y (Or.inl ⟨ha, by omega⟩))

/-- `K₄` is 3-connected: deleting at most two vertices leaves a nonempty complete graph. -/
private theorem k4_vertexConnected : (Graph k4).IsVertexConnected 3 := by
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

open Classical in
/-- Every vertex of `K₃,₃` has the three vertices of the other side as neighbours. -/
private theorem k33_regular : (Graph k33).IsRegularOfDegree 3 := by
  intro v
  rw [← card_neighborFinset_eq_degree]
  have : (Graph k33).neighborFinset v =
      (Finset.univ : Finset (Fin 6)).filter (fun w : Fin 6 => ((w : ℕ) < 3 ↔ ¬ (v : ℕ) < 3)) := by
    ext w
    rw [mem_neighborFinset, k33_adj]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  rw [this]
  fin_cases v <;> decide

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

/-- `K₃,₃` is bipartite: color each vertex by its side. -/
private theorem k33_bipartite : (Graph k33).IsBipartite :=
  ⟨Coloring.mk (fun v => if (v : ℕ) < 3 then (0 : Fin 2) else 1) fun {u v} h heq => by
    rw [k33_adj] at h
    split_ifs at heq <;> simp_all
    omega⟩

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

/-- `K₃,₃` is well formed: 3-connected, cubic and bipartite. -/
private theorem k33_wellFormed : WellFormed k33 :=
  ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, k33_vertexConnected, k33_regular,
    k33_bipartite⟩

/-- `K₃,₃` is feasible, with the Hamiltonian cycle `0, 3, 1, 4, 2, 5, 0`. -/
private theorem k33_feasible : HamiltonianCycleUndirectedFeasible k33 := by
  have h : ∀ u v : Fin 6, (u : ℕ) < 3 → 3 ≤ (v : ℕ) → (Graph k33).Adj u v ∧ (Graph k33).Adj v u :=
    fun u v hu hv => ⟨(k33_adj u v).2 (Or.inl ⟨hu, hv⟩), (k33_adj v u).2 (Or.inr ⟨hu, hv⟩)⟩
  refine ⟨by decide, fun _ => ⟨0, .cons (h 0 3 (by decide) (by decide)).1
    (.cons (h 1 3 (by decide) (by decide)).2 (.cons (h 1 4 (by decide) (by decide)).1
    (.cons (h 2 4 (by decide) (by decide)).2 (.cons (h 2 5 (by decide) (by decide)).1
    (.cons (h 0 5 (by decide) (by decide)).2 .nil))))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- `K₄` is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem k4_feasible : HamiltonianCycleUndirectedFeasible k4 := by
  refine ⟨by decide, fun _ => ⟨0, .cons ((k4_adj 0 1).2 (by decide)) (.cons ((k4_adj 1 2).2
    (by decide)) (.cons ((k4_adj 2 3).2 (by decide)) (.cons ((k4_adj 3 0).2 (by decide)) .nil))),
    ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The decision problem accepts the encoding of `K₃,₃`. -/
example : hamiltonianCircuitThreeConnectedCubicBipartiteDec (bitEncode k33) = true := by
  simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, bitDecode_bitEncode, k33_wellFormed,
    k33_feasible]

/-- It rejects `K₄`, which is Hamiltonian, 3-connected and cubic but not bipartite: only the
bipartite clause rejects it. -/
example : (Graph k4).IsVertexConnected 3 ∧ HamiltonianCycleUndirectedFeasible k4 ∧
    hamiltonianCircuitThreeConnectedCubicBipartiteDec (bitEncode k4) = false := by
  have hw : ¬ WellFormed k4 := fun h => k4_not_bipartite h.2.2.2
  exact ⟨k4_vertexConnected, k4_feasible, by
    simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, bitDecode_bitEncode, hw]⟩

open Classical in
/-- `K₄` is cubic as well, so bipartiteness is the only failing clause. -/
example : (Graph k4).IsRegularOfDegree 3 := k4_regular

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has no vertex. -/
example : ¬ WellFormed (0, []) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitThreeConnectedCubicBipartiteDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitThreeConnectedCubicBipartiteDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitThreeConnectedCubicBipartite
