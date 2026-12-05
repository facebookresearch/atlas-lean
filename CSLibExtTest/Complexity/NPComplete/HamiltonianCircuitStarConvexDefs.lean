/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitStarConvexDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStarConvex

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
open FeedbackVertexSetStarConvex (IsStarConvex)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitStarConvexDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitStarConvexDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : HamiltonianCycleUndirectedInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2) :=
  SimpleGraph.fromRel_adj _ _ _

/-- In a star graph, a set of vertices that contains the centre induces a preconnected graph. -/
private theorem star_preconnected {X : Type*} (c : X) (S : Set X) (hc : c ∈ S) :
    ((SimpleGraph.starGraph c).induce S).Preconnected := by
  have toC : ∀ a : S, ((SimpleGraph.starGraph c).induce S).Reachable a ⟨c, hc⟩ := fun a => by
    by_cases h : a.1 = c
    · exact (Subtype.ext h : a = ⟨c, hc⟩) ▸ .refl _
    · exact SimpleGraph.Adj.reachable (by simp [SimpleGraph.starGraph_adj, h])
  exact fun a b => (toC a).trans (toC b).symm

/-- In a star graph, a set of two or more vertices that misses the centre induces a graph without
edges, which is not preconnected. -/
private theorem star_not_preconnected {X : Type*} (c : X) (S : Set X) (hc : c ∉ S) {x z : X}
    (hx : x ∈ S) (hz : z ∈ S) (hxz : x ≠ z) :
    ¬ ((SimpleGraph.starGraph c).induce S).Preconnected := by
  intro h
  obtain ⟨p⟩ := h ⟨x, hx⟩ ⟨z, hz⟩
  cases p with
  | nil => exact hxz rfl
  | @cons _ w _ hw _ =>
    simp [SimpleGraph.starGraph_adj] at hw
    rcases hw.2 with h | h
    · exact hc (h ▸ hx)
    · exact hc (h ▸ w.2)

/-- The triangle `0 - 1 - 2 - 0`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The triangle is a complete graph. -/
private theorem triangle_graph : Graph triangle = ⊤ := by
  ext u v
  rw [graph_adj, SimpleGraph.top_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- A copy of the cycle graph visits every vertex of the complete graph on `Fin 3` once. -/
private theorem top_isHamiltonian_3 : (⊤ : SimpleGraph (Fin 3)).IsHamiltonian :=
  (SimpleGraph.isHamiltonian_iff_cycleGraph_isContained (by simp)).2
    ⟨⟨⟨Fin.cast (Fintype.card_fin _), fun {a b} h => (SimpleGraph.top_adj _ _).2 fun e =>
      h.ne (Fin.cast_injective (Fintype.card_fin _) e)⟩, Fin.cast_injective (Fintype.card_fin _)⟩⟩

/-- The triangle has the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle :=
  ⟨le_rfl, triangle_graph ▸ top_isHamiltonian_3⟩

/-- The path `0 - 1 - 2`. -/
private abbrev path : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2)])

/-- The edge `{0, 1}` of the path is a bridge, so the path has no Hamiltonian cycle. -/
private theorem path_not_feasible : ¬ HamiltonianCycleUndirectedFeasible path := by
  rintro ⟨-, h⟩
  apply SimpleGraph.IsBridge.not_isHamiltonian (e := s(0, 1)) _ h
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨p⟩
  obtain ⟨d, -, h0, h1⟩ := p.exists_boundary_dart {0} rfl (by simp)
  have hd := d.adj
  rw [Set.mem_singleton_iff] at h0
  rw [h0] at hd
  revert hd h1
  generalize d.snd = w
  intro h1 hd
  simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff, graph_adj] at hd
  fin_cases w <;> simp_all

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The square is its own Hamiltonian cycle. -/
private theorem square_isHamiltonian : (Graph square).IsHamiltonian := by
  have a : ∀ u v : Fin 4, (u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 0)] → (Graph square).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0,
      (.cons (a 0 1 (by simp)) (.cons (a 1 2 (by simp)) (.cons (a 2 3 (by simp))
          (.cons (a 3 0 (by simp)) .nil)))), ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- The even vertices form a side `X` containing the centre `0`, and both odd vertices see `0`:
the square is star convex. -/
private theorem square_isStarConvex : IsStarConvex (Graph square) := by
  refine ⟨{v | v.val % 2 = 0}, fun u v h => ?_, ⟨0, by simp⟩, fun y hy => star_preconnected _ _ ?_⟩
  · rw [graph_adj] at h
    fin_cases u <;> fin_cases v <;> simp_all
  · simp only [Set.mem_ofPred_eq] at hy
    rw [Set.mem_ofPred_eq, graph_adj]
    fin_cases y <;> simp_all

/-- The star convex square has a Hamiltonian cycle: the decision problem accepts. -/
example : hamiltonianCircuitStarConvexDec (bitEncode square) = true := by
  have hw : WellFormed square :=
    ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, square_isStarConvex⟩
  have hf : HamiltonianCycleUndirectedFeasible square := ⟨by decide, square_isHamiltonian⟩
  simp [hamiltonianCircuitStarConvexDec, bitDecode_bitEncode, hw, hf]

/-- The path is star convex (the side `{0, 2}`, centre `0`, seen by `1`) but has no Hamiltonian
cycle: the decision problem rejects. -/
example : WellFormed path ∧ hamiltonianCircuitStarConvexDec (bitEncode path) = false := by
  have hs : IsStarConvex (Graph path) := by
    refine ⟨{0, 2}, fun u v h => ?_, ⟨0, by simp⟩, fun y hy => star_preconnected _ _ ?_⟩
    · rw [graph_adj] at h
      fin_cases u <;> fin_cases v <;> simp_all
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hy
      rw [Set.mem_ofPred_eq, graph_adj]
      fin_cases y <;> simp_all
  exact ⟨⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, hs⟩,
    by simp [hamiltonianCircuitStarConvexDec, bitDecode_bitEncode, path_not_feasible]⟩

/-- The triangle has a Hamiltonian cycle but no side `X` that every edge leaves: the decision
problem rejects it. -/
example : HamiltonianCycleUndirectedFeasible triangle ∧
    hamiltonianCircuitStarConvexDec (bitEncode triangle) = false := by
  have hw : ¬ WellFormed triangle := by
    rintro ⟨-, X, hX, -⟩
    have h₀ := hX 0 1 ((graph_adj _ _ _).2 (by decide))
    have h₁ := hX 1 2 ((graph_adj _ _ _).2 (by decide))
    have h₂ := hX 2 0 ((graph_adj _ _ _).2 (by decide))
    tauto
  exact ⟨triangle_feasible, by simp [hamiltonianCircuitStarConvexDec, bitDecode_bitEncode, hw]⟩

/-- The cycle `0 - 1 - 2 - 3 - 4 - 5 - 0`. -/
private abbrev hexagon : HamiltonianCycleUndirectedInstance :=
  (6, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)])

/-- The six-cycle is bipartite but not star convex: each side holds three vertices, and whichever
of them is the centre, the opposite vertex outside the side sees the other two only. -/
private theorem hexagon_not_isStarConvex : ¬ IsStarConvex (Graph hexagon) := by
  rintro ⟨X, hX, ⟨c, hcX⟩, hc⟩
  have adj : ∀ u v : Fin 6, ((u : ℕ), (v : ℕ)) ∈ hexagon.2 ∨ ((v : ℕ), (u : ℕ)) ∈ hexagon.2 →
      u ≠ v → (Graph hexagon).Adj u v := fun u v h hne => (graph_adj _ _ _).2 ⟨hne, h⟩
  have na : ∀ u v : Fin 6,
      ¬ (((u : ℕ), (v : ℕ)) ∈ hexagon.2 ∨ ((v : ℕ), (u : ℕ)) ∈ hexagon.2) →
      ¬ (Graph hexagon).Adj u v := fun u v h h' => h ((graph_adj _ _ _).1 h').2
  have h01 := hX 0 1 (adj 0 1 (by decide) (by decide))
  have h12 := hX 1 2 (adj 1 2 (by decide) (by decide))
  have h23 := hX 2 3 (adj 2 3 (by decide) (by decide))
  have h34 := hX 3 4 (adj 3 4 (by decide) (by decide))
  have h45 := hX 4 5 (adj 4 5 (by decide) (by decide))
  have bad : ∀ y a b : Fin 6, y ∉ X → (ha : a ∈ X) → (hb : b ∈ X) → (Graph hexagon).Adj y a →
      (Graph hexagon).Adj y b → a ≠ b → ¬ (Graph hexagon).Adj y c → False :=
    fun y a b hy ha hb hya hyb hab hyc =>
      star_not_preconnected ⟨c, hcX⟩ {x : X | (Graph hexagon).Adj y x} hyc
        (x := ⟨a, ha⟩) (z := ⟨b, hb⟩) hya hyb (fun e => hab (congrArg Subtype.val e)) (hc y hy)
  by_cases h0 : (0 : Fin 6) ∈ X
  · have h1 : (1 : Fin 6) ∉ X := by tauto
    have h2 : (2 : Fin 6) ∈ X := by tauto
    have h3 : (3 : Fin 6) ∉ X := by tauto
    have h4 : (4 : Fin 6) ∈ X := by tauto
    have h5 : (5 : Fin 6) ∉ X := by tauto
    fin_cases c
    · exact bad 3 2 4 h3 h2 h4 (adj 3 2 (by decide) (by decide)) (adj 3 4 (by decide) (by decide))
        (by decide) (na 3 0 (by decide))
    · exact h1 hcX
    · exact bad 5 4 0 h5 h4 h0 (adj 5 4 (by decide) (by decide)) (adj 5 0 (by decide) (by decide))
        (by decide) (na 5 2 (by decide))
    · exact h3 hcX
    · exact bad 1 0 2 h1 h0 h2 (adj 1 0 (by decide) (by decide)) (adj 1 2 (by decide) (by decide))
        (by decide) (na 1 4 (by decide))
    · exact h5 hcX
  · have h1 : (1 : Fin 6) ∈ X := by tauto
    have h2 : (2 : Fin 6) ∉ X := by tauto
    have h3 : (3 : Fin 6) ∈ X := by tauto
    have h4 : (4 : Fin 6) ∉ X := by tauto
    have h5 : (5 : Fin 6) ∈ X := by tauto
    fin_cases c
    · exact h0 hcX
    · exact bad 4 3 5 h4 h3 h5 (adj 4 3 (by decide) (by decide)) (adj 4 5 (by decide) (by decide))
        (by decide) (na 4 1 (by decide))
    · exact h2 hcX
    · exact bad 0 1 5 h0 h1 h5 (adj 0 1 (by decide) (by decide)) (adj 0 5 (by decide) (by decide))
        (by decide) (na 0 3 (by decide))
    · exact h4 hcX
    · exact bad 2 1 3 h2 h1 h3 (adj 2 1 (by decide) (by decide)) (adj 2 3 (by decide) (by decide))
        (by decide) (na 2 5 (by decide))

/-- The six-cycle is its own Hamiltonian cycle. -/
private theorem hexagon_isHamiltonian : (Graph hexagon).IsHamiltonian := by
  have a : ∀ u v : Fin 6, (u, v) ∈ [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 0)] →
      (Graph hexagon).Adj u v := by
    intro u v h
    rw [graph_adj]
    fin_cases u <;> fin_cases v <;> simp_all
  refine fun _ => ⟨0,
      (.cons (a 0 1 (by simp)) (.cons (a 1 2 (by simp)) (.cons (a 2 3 (by simp))
          (.cons (a 3 4 (by simp)) (.cons (a 4 5 (by simp)) (.cons (a 5 0 (by simp)) .nil)))))),
              ?_, ?_⟩
  · rw [SimpleGraph.Walk.cons_isCycle_iff, SimpleGraph.Walk.isPath_def]
    simp
  · intro v
    fin_cases v <;> rfl

/-- The six-cycle is bipartite and Hamiltonian, but not star convex: the decision problem rejects
it. -/
example : (Graph hexagon).IsBipartite ∧ HamiltonianCycleUndirectedFeasible hexagon ∧
    hamiltonianCircuitStarConvexDec (bitEncode hexagon) = false := by
  have hw : ¬ WellFormed hexagon := fun h => hexagon_not_isStarConvex h.2
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => (⟨v.val % 2, Nat.mod_lt _ two_pos⟩ : Fin 2))
      fun {u v} h => by
        rw [graph_adj] at h
        fin_cases u <;> fin_cases v <;> simp_all⟩,
    ⟨by decide, hexagon_isHamiltonian⟩, by simp [hamiltonianCircuitStarConvexDec,
        bitDecode_bitEncode, hw]⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : hamiltonianCircuitStarConvexDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitStarConvexDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitStarConvex
