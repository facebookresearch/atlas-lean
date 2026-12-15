/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.EulerianTurningCost
public import MathlibExtTest.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section

open scoped NNRat

namespace MathlibExtTest.EulerianTurningCost

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph
open MathlibExtTest.EdgeIndexedMultigraph (single)

/-- Two vertices joined by four parallel edges. -/
def quad : EdgeIndexedMultigraph (Fin 2) (Fin 4) where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

theorem quad_ends (e : Fin 4) : quad.ends e = s(0, 1) := rfl

theorem quad_ends' (e : Fin 4) : quad.ends e = s(1, 0) := Sym2.eq_swap

instance (v : Fin 2) : DecidablePred fun e => quad.Inc v e := fun e =>
  inferInstanceAs (Decidable (v ∈ quad.ends e))

instance (v : Fin 2) : DecidablePred fun e => single.Inc v e := fun e =>
  inferInstanceAs (Decidable (v ∈ single.ends e))

/-- The circuit traversing the edges in the order `0, 1, 2, 3`. -/
def circA : quad.IndexedWalk 0 0 :=
  .cons 0 (quad_ends 0) (.cons 1 (quad_ends' 1) (.cons 2 (quad_ends 2)
    (.cons 3 (quad_ends' 3) (.nil 0))))

/-- The circuit traversing the edges in the order `0, 2, 1, 3`. -/
def circB : quad.IndexedWalk 0 0 :=
  .cons 0 (quad_ends 0) (.cons 2 (quad_ends' 2) (.cons 1 (quad_ends 1)
    (.cons 3 (quad_ends' 3) (.nil 0))))

/-- A walk that is not closed: it traverses edge `0` once. -/
def walkOne : quad.IndexedWalk 0 1 :=
  .cons 0 (quad_ends 0) (.nil 1)

/-- Turning costs: the pairs `{0, 2}` and `{1, 3}` cost one, all others zero. -/
def crossCost : TurningCosts (Fin 2) (Fin 4) := fun _ s =>
  if s = s(0, 2) ∨ s = s(1, 3) then 1 else 0

/-- Turning costs: every pair at vertex `1` costs one, pairs at vertex `0` cost zero. -/
def vertexCost : TurningCosts (Fin 2) (Fin 4) := fun v _ => if v = 1 then 1 else 0

/-! ### Eulerian multigraphs -/

theorem quad_degree (v : Fin 2) : quad.degree v = 4 := by
  rw [← quad.filter_inc_card v]
  fin_cases v <;> decide

theorem quad_connected : quad.underlying.Connected := by
  have h01 : quad.underlying.Adj 0 1 := quad.underlying_adj.mpr ⟨0, rfl⟩
  rw [SimpleGraph.connected_iff]
  refine ⟨fun u v => ?_, ⟨0⟩⟩
  fin_cases u <;> fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h01.reachable
  · exact h01.symm.reachable
  · exact SimpleGraph.Reachable.refl _

example : quad.IsEulerianGraph :=
  ⟨quad_connected, fun v => by rw [quad_degree]; decide⟩

example : ¬ single.IsEulerianGraph := by
  rintro ⟨-, h⟩
  have h0 := h 0
  rw [← single.filter_inc_card 0] at h0
  revert h0
  decide

/-! ### Pairings and transition systems -/

example : quad.IsPairing 0 s(0, 1) :=
  ⟨0, 1, rfl, by decide, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

example : ¬ quad.IsPairing 0 s(2, 2) := by
  rintro ⟨e, f, h, hne, -, -⟩
  rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl

example : quad.IsTransitionSystem 0 {s(0, 1), s(2, 3)} := by
  refine ⟨fun s hs => ?_, fun e _ => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact ⟨0, 1, rfl, by decide, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨2, 3, rfl, by decide, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  · fin_cases e
    · refine ⟨s(0, 1), ⟨by simp, by simp⟩, fun s ⟨hs, he⟩ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rfl
      · simp at he
    · refine ⟨s(0, 1), ⟨by simp, by simp⟩, fun s ⟨hs, he⟩ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · rfl
      · simp at he
    · refine ⟨s(2, 3), ⟨by simp, by simp⟩, fun s ⟨hs, he⟩ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · simp at he
      · rfl
    · refine ⟨s(2, 3), ⟨by simp, by simp⟩, fun s ⟨hs, he⟩ => ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl
      · simp at he
      · rfl

example : ¬ quad.IsTransitionSystem 0 ∅ := by
  rintro ⟨-, h⟩
  obtain ⟨s, ⟨hs, -⟩, -⟩ := h 0 (Sym2.mem_mk_left _ _)
  simp at hs

example : ¬ quad.IsTransitionSystem 0 {s(0, 1), s(1, 2)} := by
  rintro ⟨-, h⟩
  obtain ⟨s, -, hu⟩ := h 1 (Sym2.mem_mk_left _ _)
  have h1 := hu s(0, 1) ⟨by simp, by simp⟩
  have h2 := hu s(1, 2) ⟨by simp, by simp⟩
  have := h1.trans h2.symm
  revert this
  decide

/-! ### An isolated vertex -/

/-- Three vertices, two parallel edges between `0` and `1`, and vertex `2` isolated. -/
def iso : EdgeIndexedMultigraph (Fin 3) (Fin 2) where
  ends _ := s(0, 1)
  loopless := by
    intro _ v
    fin_cases v <;> decide

example : iso.IsPairing 0 s(0, 1) :=
  ⟨0, 1, rfl, by decide, Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩

example : ¬ iso.IsEulerianGraph := by
  rintro ⟨hc, -⟩
  obtain ⟨w⟩ := hc.preconnected 2 0
  have hlen : 0 < w.length := by
    rcases Nat.eq_zero_or_pos w.length with h | h
    · exact absurd (Walk.eq_of_length_eq_zero h) (by decide)
    · exact h
  have hadj := w.adj_getVert_succ hlen
  rw [Walk.getVert_zero] at hadj
  obtain ⟨e, he⟩ := iso.underlying_adj.mp hadj
  have h01 : iso.ends e = s(0, 1) := rfl
  rw [h01] at he
  rcases Sym2.eq_iff.mp he with ⟨h1, -⟩ | ⟨-, h1⟩ <;> exact absurd h1 (by decide)

theorem iso_not_isPairing : ¬ iso.IsPairing 2 s(0, 1) := by
  rintro ⟨e, f, -, -, he, -⟩
  rw [inc_iff] at he
  change (2 : Fin 3) ∈ s(0, 1) at he
  revert he
  decide

example : ¬ iso.IsTransitionSystem 2 {s(0, 1)} := fun h =>
  iso_not_isPairing (h.1 _ (Finset.mem_singleton_self _))

/-! ### Turns, transition systems and turning costs of walks -/

theorem circA_edges : circA.edges = [0, 1, 2, 3] := rfl

theorem circA_eulerian : circA.IsEulerian := by
  rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff, circA_edges]
  exact ⟨by decide, by decide⟩

theorem circB_eulerian : circB.IsEulerian := by
  rw [IndexedWalk.isEulerian_iff, IndexedWalk.isTrail_iff]
  exact ⟨by decide, by decide⟩

theorem circA_turns :
    circA.turns = [(1, s(0, 1)), (0, s(1, 2)), (1, s(2, 3)), (0, s(3, 0))] := by
  decide

theorem circB_turns :
    circB.turns = [(1, s(0, 2)), (0, s(2, 1)), (1, s(1, 3)), (0, s(3, 0))] := by
  decide

example : walkOne.turns = [(1, s(0, 0))] := by
  decide

example : circA.turns ≠ circB.turns := by
  decide

example : circA.transitionSystem 0 = {s(1, 2), s(3, 0)} := by
  decide

example : circB.transitionSystem 1 = {s(0, 2), s(1, 3)} := by
  decide

example : circA.transitionSystem 1 ≠ circB.transitionSystem 1 := by
  decide

theorem circA_cost : circA.turningCost crossCost = 0 := by
  rw [IndexedWalk.turningCost, circA_turns]
  norm_num [crossCost, Sym2.eq_iff]

theorem circB_cost : circB.turningCost crossCost = 2 := by
  rw [IndexedWalk.turningCost, circB_turns]
  norm_num [crossCost, Sym2.eq_iff]

example : circA.turningCost vertexCost = 2 := by
  rw [IndexedWalk.turningCost, circA_turns]
  norm_num [vertexCost]

example : circA.turningCost crossCost ≠ circB.turningCost crossCost := by
  rw [circA_cost, circB_cost]
  norm_num

example : circB.turningCost crossCost =
    ∑ v, ∑ s ∈ circB.transitionSystem v, crossCost v s :=
  turningCost_eq_sum_transitionSystem crossCost circB_eulerian

example (v : Fin 2) : quad.IsTransitionSystem v (circB.transitionSystem v) :=
  isTransitionSystem_transitionSystem circB_eulerian v

example (v : Fin 2) (s : Sym2 (Fin 4)) (hs : s ∈ circA.transitionSystem v) :
    crossCost v s = 0 :=
  (turningCost_eq_zero_iff_transitionSystem crossCost circA_eulerian).mp circA_cost v s hs

example {p : quad.IndexedWalk 0 0} (hp : p.IsEulerian) :
    ¬ (s(0, 1) ∈ p.transitionSystem 0 ∧ s(0, 1) ∈ p.transitionSystem 1) := by
  rintro ⟨h₀, h₁⟩
  exact false_of_closed_parallelPair hp (quad_ends 0) (quad_ends 1)
    (by decide : (2 : Fin 4) ≠ 0) (by decide) h₀ h₁

/-! ### Optimal Eulerian circuits -/

example : quad.IsOptimalEulerianCircuit crossCost circA :=
  ⟨circA_eulerian, fun _ _ _ => by rw [circA_cost]; simp⟩

example : ¬ quad.IsOptimalEulerianCircuit crossCost circB := by
  intro h
  have := h.2 0 circA circA_eulerian
  rw [circA_cost, circB_cost] at this
  norm_num at this

/-! ### The twice-subdivided multigraph and its line graph -/

/-- The half-edge of edge `e` at vertex `0`. -/
def h0 (e : Fin 4) : quad.HalfEdge := ⟨(0, e), Sym2.mem_mk_left _ _⟩

/-- The half-edge of edge `e` at vertex `1`. -/
def h1 (e : Fin 4) : quad.HalfEdge := ⟨(1, e), Sym2.mem_mk_right _ _⟩

example : quad.subdivideTwice.ends (.inl (h0 2)) = s(.inl 0, .inr (h0 2)) := rfl

example : quad.subdivideTwice.ends (.inr 2) = s(.inr (h0 2), .inr (h1 2)) := by
  decide

example : quad.subdivideTwice.ends (.inr 2) ≠ quad.subdivideTwice.ends (.inr 3) := by
  decide

example : quad.subdivideTwice.ends (.inl (h0 2)) ≠ quad.subdivideTwice.ends (.inl (h1 2)) := by
  decide

example : quad.subdivideTwice.lineGraph.Adj (.inl (h0 0)) (.inl (h0 2)) :=
  quad.lineGraph_subdivideTwice_adj_inl_inl.mpr ⟨by decide, rfl⟩

example : ¬ quad.subdivideTwice.lineGraph.Adj (.inl (h0 0)) (.inl (h1 2)) := by
  rw [quad.lineGraph_subdivideTwice_adj_inl_inl]
  decide

example : quad.subdivideTwice.lineGraph.Adj (.inl (h1 3)) (.inr 3) :=
  quad.lineGraph_subdivideTwice_adj_inl_inr.mpr rfl

example : ¬ quad.subdivideTwice.lineGraph.Adj (.inr 1) (.inl (h1 3)) := by
  rw [quad.lineGraph_subdivideTwice_adj_inr_inl]
  decide

example : quad.lineWeight crossCost s(.inl (h0 0), .inl (h0 2)) = 1 := by
  rw [lineWeight_inl_inl]
  norm_num [h0, crossCost, Sym2.eq_iff]

example : quad.lineWeight crossCost s(.inl (h0 0), .inl (h0 1)) = 0 := by
  rw [lineWeight_inl_inl]
  norm_num [h0, crossCost, Sym2.eq_iff]

example : quad.lineWeight crossCost s(.inl (h0 0), .inl (h1 2)) = 0 := by
  rw [lineWeight_inl_inl]
  norm_num [h0, h1]

example : quad.lineWeight vertexCost s(.inl (h1 0), .inr 0) = 0 :=
  quad.lineWeight_inl_inr vertexCost (h1 0) 0

/-- A one-step walk joining two half-edges at vertex `0`. -/
def stepCross : quad.subdivideTwice.lineGraph.Walk (.inl (h0 0)) (.inl (h0 2)) :=
  .cons ((quad.lineGraph_subdivideTwice_adj_inl_inl (h := h0 0) (h' := h0 2)).mpr
    ⟨by decide, rfl⟩) .nil

/-- A one-step walk from a half-edge to the middle edge of the same edge. -/
def stepMiddle : quad.subdivideTwice.lineGraph.Walk (.inl (h0 0)) (.inr 0) :=
  .cons ((quad.lineGraph_subdivideTwice_adj_inl_inr (h := h0 0) (e := 0)).mpr rfl) .nil

theorem stepCross_weight : quad.tourWeight crossCost stepCross = 1 := by
  simp only [tourWeight, stepCross, Walk.edges_cons, Walk.edges_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, lineWeight_inl_inl]
  norm_num [h0, crossCost, Sym2.eq_iff]

theorem stepMiddle_weight : quad.tourWeight crossCost stepMiddle = 0 := by
  simp only [tourWeight, stepMiddle, Walk.edges_cons, Walk.edges_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, add_zero, lineWeight_inl_inr]

example : quad.tourWeight crossCost stepCross ≠ quad.tourWeight crossCost stepMiddle := by
  rw [stepCross_weight, stepMiddle_weight]
  norm_num

/-! ### The correspondence with Hamiltonian cycles -/

example : ∃ (a : quad.HalfEdge ⊕ Fin 4) (H : quad.subdivideTwice.lineGraph.Walk a a),
    H.IsHamiltonianCycle ∧ quad.tourWeight crossCost H = 0 := by
  obtain ⟨a, H, hH, hw⟩ := quad.exists_isHamiltonianCycle_of_isEulerian crossCost circA_eulerian
  exact ⟨a, H, hH, hw.trans circA_cost⟩

example {a : quad.HalfEdge ⊕ Fin 4} {H : quad.subdivideTwice.lineGraph.Walk a a}
    (hH : H.IsHamiltonianCycle) :
    ∃ (u : Fin 2) (p : quad.IndexedWalk u u), p.IsEulerian ∧
      p.turningCost vertexCost = quad.tourWeight vertexCost H :=
  quad.exists_isEulerian_of_isHamiltonianCycle vertexCost hH

end MathlibExtTest.EulerianTurningCost
