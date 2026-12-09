/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open ConstrainedTriangulation (ConstrainedTriangulationInstance SegmentsMeetAtEndpoints coord point)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : FlipDistancePointSetTriangulationInstance) :
    flipDistancePointSetTriangulationDec (bitEncode i) = true ↔
      WellFormed i ∧ FlipDistancePointSetTriangulationFeasible i := by
  simp [flipDistancePointSetTriangulationDec, bitDecode_bitEncode]

/-- Adjacency in an edge-list graph: distinct vertices with the edge listed in either
orientation. -/
private theorem adj_iff {n : ℕ} (es : List (ℕ × ℕ)) (u v : Fin n) :
    (Cslib.Complexity.Karp.edgeGraph n es).Adj u v ↔
      u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ es ∨ ((v : ℕ), (u : ℕ)) ∈ es) := by
  simp [Cslib.Complexity.Karp.edgeGraph]

/-- A walk between distinct vertices starts with an edge at its first vertex. -/
private theorem first_adj {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (h : u ≠ v) : ∃ w, G.Adj u w ∧ s(u, w) ∈ p.edges := by
  cases p with
  | nil => exact absurd rfl h
  | cons ha p => exact ⟨_, ha, by simp⟩

/-- Two points `(0, 0)` and `(1, 0)`. -/
private abbrev twoPts : List ((ℕ × ℕ) × (ℕ × ℕ)) := [((0, 0), (0, 0)), ((1, 0), (0, 0))]

/-- Two vertices have only one pair. -/
private theorem fin2_pair : ∀ v w x y : Fin 2, v ≠ w → x ≠ y → s(v, w) = s(x, y) := by decide

/-- Distinct vertices of two are the listed edge `(0, 1)`, in some orientation. -/
private theorem fin2_adj : ∀ a b : Fin 2, a ≠ b →
    a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ [(0, 1)] ∨ ((b : ℕ), (a : ℕ)) ∈ [(0, 1)]) := by decide

/-- With one edge there are no two distinct segments, so they meet only at endpoints. -/
private theorem edge_meet (c : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    SegmentsMeetAtEndpoints (2, [], c) (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := by
  intro v w x y h1 h2 hne
  exact absurd (fin2_pair v w x y h1.ne h2.ne) hne

/-- The single edge triangulates two points: no graph on two points has more edges. -/
private theorem edge_tri (c : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    Maximal (SegmentsMeetAtEndpoints (2, [], c)) (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]) := by
  refine ⟨edge_meet c, fun T _ _ => ?_⟩
  intro a b hab
  exact (adj_iff _ _ _).2 (fin2_adj a b (T.ne_of_adj hab))

/-- The segment between the two points, as both triangulations, with the bound `K`. -/
private abbrev seg (K : ℕ) : FlipDistancePointSetTriangulationInstance :=
  (2, twoPts, [(0, 1)], [(0, 1)], K)

/-- `seg 1` is well formed: distinct points, no three of them, and the segment triangulates. -/
private theorem seg_wellFormed : WellFormed (seg 1) := by
  refine ⟨rfl, ?_, ?_, by decide, by decide, edge_tri twoPts, edge_tri twoPts, by decide⟩
  · intro a b h
    revert h
    revert a b
    decide
  · intro u v w h1 h2 h3
    exfalso
    revert h1 h2 h3
    revert u v w
    decide

/-- Equal triangulations are at flip distance `0`. -/
private theorem seg_feasible (K : ℕ) : FlipDistancePointSetTriangulationFeasible (seg K) :=
  ⟨.nil, Nat.zero_le _⟩

/-- The decision problem accepts the encoding of `seg 1`. -/
example : flipDistancePointSetTriangulationDec (bitEncode (seg 1)) = true := by
  simp [flipDistancePointSetTriangulationDec, bitDecode_bitEncode, seg_wellFormed, seg_feasible]

/-- A flip removes an edge `e` and inserts an edge `f ≠ e`; when `f` is already present it
merely removes `e`, as here with `e = s(0, 1)` and `f = s(1, 2)`. -/
example : IsFlip (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2)])
    (Cslib.Complexity.Karp.edgeGraph 3 [(1, 2)]) := by
  refine ⟨s(0, 1), (SimpleGraph.mem_edgeSet _).2 ((adj_iff _ _ _).2 (by decide)), s(1, 2),
    by decide, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, SimpleGraph.mem_edgeSet,
      adj_iff]
    revert a b
    decide

/-- Malformed: both vertices at `(0, 0)`. The equal triangulations are at distance `0`, so the
feasibility predicate alone accepts the instance. -/
example : FlipDistancePointSetTriangulationFeasible
      (2, [((0, 0), (0, 0)), ((0, 0), (0, 0))], [(0, 1)], [(0, 1)], 1) ∧
    ¬ WellFormed ((2, [((0, 0), (0, 0)), ((0, 0), (0, 0))], [(0, 1)], [(0, 1)], 1) :
      FlipDistancePointSetTriangulationInstance) :=
  ⟨⟨.nil, Nat.zero_le _⟩, fun h => absurd (h.2.1 (a₁ := 0) (a₂ := 1) rfl) (by decide)⟩

/-- Malformed: the empty graph is not a triangulation, since the segment can be added. Only
`WellFormed` checks this: the equal empty graphs are at distance `0`, so the feasibility predicate
alone accepts the instance. -/
example : FlipDistancePointSetTriangulationFeasible (2, twoPts, [], [], 1) ∧
    ¬ WellFormed ((2, twoPts, [], [], 1) : FlipDistancePointSetTriangulationInstance) := by
  refine ⟨⟨.nil, Nat.zero_le _⟩, fun h => ?_⟩
  have hle : Cslib.Complexity.Karp.edgeGraph 2 [] ≤ Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] := by
    intro a b hab
    exact absurd ((adj_iff _ _ _).1 hab).2 (by simp)
  have := h.2.2.2.2.2.1.2 (edge_meet twoPts) hle ((adj_iff (n := 2) [(0, 1)] 0 1).2 (by decide))
  exact absurd ((adj_iff _ _ _).1 this).2 (by simp)

/-- Malformed: the bound `K = 0`. -/
example : FlipDistancePointSetTriangulationFeasible (seg 0) ∧ ¬ WellFormed (seg 0) :=
  ⟨seg_feasible 0, fun h => absurd h.2.2.2.2.2.2.2 (by decide)⟩

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : flipDistancePointSetTriangulationDec [true] = false := by
  have h : bitDecode (α := FlipDistancePointSetTriangulationInstance) [true] = none := rfl
  simp [flipDistancePointSetTriangulationDec, h]

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation
