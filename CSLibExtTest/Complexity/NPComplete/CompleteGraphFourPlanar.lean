/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Karp.Color
public import MathlibExt.Combinatorics.SimpleGraph.Planarity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# A planar drawing of `K₄`

A straight-line drawing of the complete graph on four vertices, given as an edge list, shared by
the tests of the restricted classes of planar graphs, and the planarity of graphs that map
injectively into a planar graph, such as the triangle.
-/

namespace MetaMathlibExt.Complexity.NPComplete.CompleteGraphFour

/-- The complete graph `K₄` on `Fin 4`, from its edge list. -/
public abbrev k4Graph : SimpleGraph (Fin 4) :=
  Cslib.Complexity.Karp.edgeGraph 4 [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

/-- The straight-line drawing of `K₄` used below. -/
private def k4Point : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)
  | 3 => (1, 1)

/-- The ordered adjacent pairs of `K₄`. -/
private theorem k4_adj_cases {a b : Fin 4} (h : k4Graph.Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨
      (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;>
    simp [k4Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `k4Point`, edges at `0` meet other edges only at shared ends. -/
private theorem k4_segments_0 (w x y : Fin 4)
    (hvw : k4Graph.Adj 0 w) (hxy : k4Graph.Adj x y)
    (hne : ({0, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (k4Point 0) (k4Point w) ∩
      SimpleGraph.Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 0, k4Point w} : Set (ℝ × ℝ)) ∩
        {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases k4_adj_cases hvw with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `k4Point`, edges at `1` meet other edges only at shared ends. -/
private theorem k4_segments_1 (w x y : Fin 4)
    (hvw : k4Graph.Adj 1 w) (hxy : k4Graph.Adj x y)
    (hne : ({1, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (k4Point 1) (k4Point w) ∩
      SimpleGraph.Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 1, k4Point w} : Set (ℝ × ℝ)) ∩
        {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases k4_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `k4Point`, edges at `2` meet other edges only at shared ends. -/
private theorem k4_segments_2 (w x y : Fin 4)
    (hvw : k4Graph.Adj 2 w) (hxy : k4Graph.Adj x y)
    (hne : ({2, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (k4Point 2) (k4Point w) ∩
      SimpleGraph.Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 2, k4Point w} : Set (ℝ × ℝ)) ∩
        {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases k4_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ |
      ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `k4Point`, edges at `3` meet other edges only at shared ends. -/
private theorem k4_segments_3 (w x y : Fin 4)
    (hvw : k4Graph.Adj 3 w) (hxy : k4Graph.Adj x y)
    (hne : ({3, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (k4Point 3) (k4Point w) ∩
      SimpleGraph.Segment (k4Point x) (k4Point y) ⊆
      ({k4Point 3, k4Point w} : Set (ℝ × ℝ)) ∩
        {k4Point x, k4Point y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases k4_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · rcases k4_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [k4Point] at hp1 hp2 hq1 hq2
      simp only [k4Point, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne

/-- `K₄` is planar: in `k4Point`, different edges meet only at shared ends. -/
public theorem k4Graph_isPlanar : k4Graph.IsPlanar := by
  have hinj : Function.Injective k4Point := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [k4Point, Prod.ext_iff]
  refine Or.inr ⟨k4Point, hinj, fun v w h => hinj.ne (k4Graph.ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact k4_segments_0 w x y hvw hxy hne
  · exact k4_segments_1 w x y hvw hxy hne
  · exact k4_segments_2 w x y hvw hxy hne
  · exact k4_segments_3 w x y hvw hxy hne


/-- A graph with an injective, adjacency-preserving map into a planar graph is planar: the
drawing of the target, composed with the map, draws it. -/
public theorem isPlanar_of_injective_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : V → W) (hφ : Function.Injective φ) (hadj : ∀ ⦃v w⦄, G.Adj v w → H.Adj (φ v) (φ w))
    (hH : H.IsPlanar) : G.IsPlanar := by
  rcases hH with hH | ⟨f, hf, hfadj, hseg⟩
  · exact Or.inl fun ⟨v⟩ => hH ⟨φ v⟩
  · refine Or.inr ⟨f ∘ φ, hf.comp hφ, fun v w h => hfadj (hadj h), fun v w x y hvw hxy hne => ?_⟩
    have hne' : ({φ v, φ w} : Set W) ≠ {φ x, φ y} := by
      intro h
      apply hne
      apply Set.image_injective.2 hφ
      simpa only [Set.image_insert_eq, Set.image_singleton] using h
    exact hseg (hadj hvw) (hadj hxy) hne'

/-- The triangle on `Fin 3`, from its edge list, is planar: it sits inside `K₄`. -/
public theorem triangle_isPlanar :
    (Cslib.Complexity.Karp.edgeGraph 3 [(0, 1), (1, 2), (0, 2)]).IsPlanar :=
  isPlanar_of_injective_hom Fin.castSucc (Fin.castSucc_injective 3) (fun v w h => by
    fin_cases v <;> fin_cases w <;> simp_all [k4Graph, Cslib.Complexity.Karp.edgeGraph])
    k4Graph_isPlanar

end MetaMathlibExt.Complexity.NPComplete.CompleteGraphFour
