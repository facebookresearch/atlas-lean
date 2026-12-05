/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanarDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoded instance exactly when it is well formed and feasible. -/
private theorem dec_bitEncode (i : IndependentSetTwoConnectedCubicPlanarInstance) :
    independentSetTwoConnectedCubicPlanarDec (bitEncode i) = true ↔ WellFormed i ∧ IndependentSetTwoConnectedCubicPlanarFeasible i := by
  simp [independentSetTwoConnectedCubicPlanarDec, bitDecode_bitEncode]

/-- The complete graph `K₄`, with bound `K`. -/
private abbrev K4 (K : ℕ) : IndependentSetTwoConnectedCubicPlanarInstance :=
  (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)], K)

/-- Two isolated vertices, with bound `1`. -/
private abbrev two : IndependentSetTwoConnectedCubicPlanarInstance := (2, [], 1)

/-- The complete graph `K₄`, with bound `1`. -/
private abbrev k4 : IndependentSetTwoConnectedCubicPlanarInstance := K4 1

/-- The complete graph `K₄`, with bound `2`. -/
private abbrev k4two : IndependentSetTwoConnectedCubicPlanarInstance := K4 2

/-- `K₄` is the complete graph: any two distinct vertices are adjacent. -/
private theorem k4_adj (K : ℕ) (u v : Fin 4) :
    (Graph (K4 K)).Adj u v ↔ u ≠ v := by
  fin_cases u <;> fin_cases v <;> simp [K4, Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The straight-line drawing of `k4` used below. -/
private def k4Point : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)
  | 3 => (1, 1)

/-- The ordered adjacent pairs of `k4`. -/
private theorem k4_adj_cases {a b : Fin 4} (h : (Graph k4).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 0 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨
      (a = 2 ∧ b = 3) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 0) ∨ (a = 3 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨
      (a = 3 ∧ b = 1) ∨ (a = 3 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `k4Point`, edges at `0` meet other edges only at shared ends. -/
private theorem k4_segments_0 (w x y : Fin 4)
    (hvw : (Graph k4).Adj 0 w) (hxy : (Graph k4).Adj x y)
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
    (hvw : (Graph k4).Adj 1 w) (hxy : (Graph k4).Adj x y)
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
    (hvw : (Graph k4).Adj 2 w) (hxy : (Graph k4).Adj x y)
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
    (hvw : (Graph k4).Adj 3 w) (hxy : (Graph k4).Adj x y)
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

/-- `k4` is planar: in `k4Point`, different edges meet only at shared ends. -/
private theorem k4_planar : (Graph k4).IsPlanar := by
  have hinj : Function.Injective k4Point := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [k4Point, Prod.ext_iff]
  refine Or.inr ⟨k4Point, hinj, fun v w h => hinj.ne ((Graph k4).ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact k4_segments_0 w x y hvw hxy hne
  · exact k4_segments_1 w x y hvw hxy hne
  · exact k4_segments_2 w x y hvw hxy hne
  · exact k4_segments_3 w x y hvw hxy hne

open Classical in
/-- Every vertex of `K₄` has the three other vertices as neighbours. -/
private theorem k4_regular (K : ℕ) :
    (Graph (K4 K)).IsRegularOfDegree 3 := by
  intro v
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have : (Graph (K4 K)).neighborFinset v = Finset.univ.erase v := by
    ext w
    simp [SimpleGraph.mem_neighborFinset, k4_adj, eq_comm]
  rw [this]
  simp

/-- `K₄` is 2-connected: deleting one vertex leaves a nonempty complete graph. -/
private theorem k4_vertexConnected (K : ℕ) :
    (Graph (K4 K)).IsVertexConnected 2 := by
  refine ⟨by simp, fun S hS => ?_⟩
  obtain ⟨v, hv⟩ : ∃ v, v ∉ S := by
    by_contra h
    simp only [not_exists, not_not] at h
    rw [Finset.eq_univ_of_forall h] at hS
    simp at hS
  have : Nonempty ((S : Set (Fin 4))ᶜ : Set (Fin 4)) := ⟨⟨v, by simpa using hv⟩⟩
  refine SimpleGraph.Connected.mk (fun a b => ?_)
  by_cases h : a = b
  · rw [h]
  · have hab : ((Graph (K4 K)).induce ((S : Set (Fin 4))ᶜ)).Adj a b :=
      (k4_adj K a.1 b.1).2 fun h' => h (Subtype.ext h')
    exact hab.reachable

/-- `K₄` with bound `1` is well formed. -/
private theorem k4_wellFormed : WellFormed k4 :=
  ⟨by decide, k4_vertexConnected 1, k4_regular 1, k4_planar, by decide, by decide⟩

/-- `K₄` with bound `2` is well formed. -/
private theorem k4two_wellFormed : WellFormed k4two :=
  ⟨by decide, k4_vertexConnected 2, k4_regular 2, k4_planar, by decide, by decide⟩

/-- Any two distinct vertices of `K₄` are adjacent, so no independent set has two vertices. -/
private theorem k4two_not_feasible : ¬ IndependentSetTwoConnectedCubicPlanarFeasible k4two := by
  rintro ⟨s, hs, hind⟩
  have h1 : 1 < s.card := by change 2 ≤ s.card at hs; omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 h1
  exact hind ha hb hab ((k4_adj 2 a b).2 hab)

/-- The decision problem accepts `K₄` with bound `1`. -/
example : independentSetTwoConnectedCubicPlanarDec (bitEncode k4) = true :=
  (dec_bitEncode _).2 ⟨k4_wellFormed, ⟨{0}, by simp, by simp⟩⟩

/-- It rejects `K₄` with bound `2`, a well-formed instance whose largest independent set has one
vertex. -/
example : WellFormed k4two ∧ independentSetTwoConnectedCubicPlanarDec (bitEncode k4two) = false :=
  ⟨k4two_wellFormed, by
    simp [independentSetTwoConnectedCubicPlanarDec, bitDecode_bitEncode, k4two_not_feasible]⟩

open Classical in
/-- It rejects two isolated vertices with bound `1`: they hold an independent set of one vertex,
and only the degree condition rejects them. -/
example : IndependentSetTwoConnectedCubicPlanarFeasible two ∧
    independentSetTwoConnectedCubicPlanarDec
      (bitEncode two) = false := by
  have hdeg : ¬ (Graph two).IsRegularOfDegree 3 := by
    intro h
    have h0 := h 0
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at h0
    have : (Graph two).neighborFinset 0 =
        ∅ :=
      Finset.eq_empty_of_forall_notMem fun w hw => by
        rw [SimpleGraph.mem_neighborFinset] at hw
        simp [two, Graph, Cslib.Complexity.Karp.edgeGraph] at hw
    rw [this] at h0
    simp at h0
  have hw : ¬ WellFormed two := fun h =>
    hdeg h.2.2.1
  exact ⟨⟨{0}, by simp, by simp⟩, by
    simp [independentSetTwoConnectedCubicPlanarDec, bitDecode_bitEncode, hw]⟩

/-- Malformed: the bound `5` exceeds the four vertices of `K₄`. -/
example : ¬ WellFormed (K4 5) := fun h =>
  absurd h.2.2.2.2.2 (by decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : independentSetTwoConnectedCubicPlanarDec [true] = false := by
  have h : bitDecode (α := IndependentSetTwoConnectedCubicPlanarInstance) [true] = none := rfl
  simp [independentSetTwoConnectedCubicPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.IndependentSetTwoConnectedCubicPlanar
