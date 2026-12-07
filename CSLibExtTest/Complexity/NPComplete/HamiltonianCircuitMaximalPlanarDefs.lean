/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanarDefs
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanar

open SimpleGraph
open MetaMathlibExt.Complexity.NPComplete.HamiltonianCycleUndirected
  (HamiltonianCycleUndirectedInstance Graph HamiltonianCycleUndirectedFeasible)
open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts an encoding exactly when the instance is well formed and
feasible. -/
example (i : HamiltonianCycleUndirectedInstance) :
    hamiltonianCircuitMaximalPlanarDec (bitEncode i) = true ↔
      WellFormed i ∧ HamiltonianCycleUndirectedFeasible i := by
  simp [hamiltonianCircuitMaximalPlanarDec, bitDecode_bitEncode]

/-- The triangle on `0, 1, 2`. -/
private abbrev triangle : HamiltonianCycleUndirectedInstance := (3, [(0, 1), (1, 2), (2, 0)])

/-- The square `0 - 1 - 2 - 3 - 0`. -/
private abbrev square : HamiltonianCycleUndirectedInstance := (4, [(0, 1), (1, 2), (2, 3), (3, 0)])

/-- The square with the diagonal `0 - 2`. -/
private abbrev squareChord : HamiltonianCycleUndirectedInstance :=
  (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)])

/-- The straight-line drawing of `triangle` used below. -/
private def trianglePoint : Fin 3 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (0, 4)

/-- The ordered adjacent pairs of `triangle`. -/
private theorem triangle_adj_cases {a b : Fin 3} (h : (Graph triangle).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨
      (a = 0 ∧ b = 2) := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `trianglePoint`, edges at `0` meet other edges only at shared ends. -/
private theorem triangle_segments_0 (w x y : Fin 3)
    (hvw : (Graph triangle).Adj 0 w) (hxy : (Graph triangle).Adj x y)
    (hne : ({0, w} : Set (Fin 3)) ≠ {x, y}) :
    SimpleGraph.Segment (trianglePoint 0) (trianglePoint w) ∩
      SimpleGraph.Segment (trianglePoint x) (trianglePoint y) ⊆
      ({trianglePoint 0, trianglePoint w} : Set (ℝ × ℝ)) ∩
        {trianglePoint x, trianglePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases triangle_adj_cases hvw with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
  · rcases triangle_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases triangle_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne

/-- In `trianglePoint`, edges at `1` meet other edges only at shared ends. -/
private theorem triangle_segments_1 (w x y : Fin 3)
    (hvw : (Graph triangle).Adj 1 w) (hxy : (Graph triangle).Adj x y)
    (hne : ({1, w} : Set (Fin 3)) ≠ {x, y}) :
    SimpleGraph.Segment (trianglePoint 1) (trianglePoint w) ∩
      SimpleGraph.Segment (trianglePoint x) (trianglePoint y) ⊆
      ({trianglePoint 1, trianglePoint w} : Set (ℝ × ℝ)) ∩
        {trianglePoint x, trianglePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases triangle_adj_cases hvw with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases triangle_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · rcases triangle_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `trianglePoint`, edges at `2` meet other edges only at shared ends. -/
private theorem triangle_segments_2 (w x y : Fin 3)
    (hvw : (Graph triangle).Adj 2 w) (hxy : (Graph triangle).Adj x y)
    (hne : ({2, w} : Set (Fin 3)) ≠ {x, y}) :
    SimpleGraph.Segment (trianglePoint 2) (trianglePoint w) ∩
      SimpleGraph.Segment (trianglePoint x) (trianglePoint y) ⊆
      ({trianglePoint 2, trianglePoint w} : Set (ℝ × ℝ)) ∩
        {trianglePoint x, trianglePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases triangle_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases triangle_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
  · exact absurd h (by decide)
  · rcases triangle_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [trianglePoint] at hp1 hp2 hq1 hq2
      simp only [trianglePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)

/-- `triangle` is planar: in `trianglePoint`, different edges meet only at shared ends. -/
private theorem triangle_planar : (Graph triangle).IsPlanar := by
  have hinj : Function.Injective trianglePoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [trianglePoint, Prod.ext_iff]
  refine Or.inr ⟨trianglePoint, hinj, fun v w h => hinj.ne ((Graph triangle).ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact triangle_segments_0 w x y hvw hxy hne
  · exact triangle_segments_1 w x y hvw hxy hne
  · exact triangle_segments_2 w x y hvw hxy hne

/-- The straight-line drawing of `square` used below. -/
private def squarePoint : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (4, 4)
  | 3 => (0, 4)

/-- The ordered adjacent pairs of `square`. -/
private theorem square_adj_cases {a b : Fin 4} (h : (Graph square).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 1 ∧ b = 0) ∨
      (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 3) := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `squarePoint`, edges at `0` meet other edges only at shared ends. -/
private theorem square_segments_0 (w x y : Fin 4)
    (hvw : (Graph square).Adj 0 w) (hxy : (Graph square).Adj x y)
    (hne : ({0, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 0) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 0, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, rfl⟩
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne

/-- In `squarePoint`, edges at `1` meet other edges only at shared ends. -/
private theorem square_segments_1 (w x y : Fin 4)
    (hvw : (Graph square).Adj 1 w) (hxy : (Graph square).Adj x y)
    (hne : ({1, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 1) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 1, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `squarePoint`, edges at `2` meet other edges only at shared ends. -/
private theorem square_segments_2 (w x y : Fin 4)
    (hvw : (Graph square).Adj 2 w) (hxy : (Graph square).Adj x y)
    (hne : ({2, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 2) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 2, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ |
      ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `squarePoint`, edges at `3` meet other edges only at shared ends. -/
private theorem square_segments_3 (w x y : Fin 4)
    (hvw : (Graph square).Adj 3 w) (hxy : (Graph square).Adj x y)
    (hne : ({3, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squarePoint 3) (squarePoint w) ∩
      SimpleGraph.Segment (squarePoint x) (squarePoint y) ⊆
      ({squarePoint 3, squarePoint w} : Set (ℝ × ℝ)) ∩
        {squarePoint x, squarePoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases square_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, rfl⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases square_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squarePoint] at hp1 hp2 hq1 hq2
      simp only [squarePoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)

/-- `square` is planar: in `squarePoint`, different edges meet only at shared ends. -/
private theorem square_planar : (Graph square).IsPlanar := by
  have hinj : Function.Injective squarePoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [squarePoint, Prod.ext_iff]
  refine Or.inr ⟨squarePoint, hinj, fun v w h => hinj.ne ((Graph square).ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact square_segments_0 w x y hvw hxy hne
  · exact square_segments_1 w x y hvw hxy hne
  · exact square_segments_2 w x y hvw hxy hne
  · exact square_segments_3 w x y hvw hxy hne

/-- The straight-line drawing of `squareChord` used below. -/
private def squareChordPoint : Fin 4 → ℝ × ℝ
  | 0 => (0, 0)
  | 1 => (4, 0)
  | 2 => (4, 4)
  | 3 => (0, 4)

/-- The ordered adjacent pairs of `squareChord`. -/
private theorem squareChord_adj_cases {a b : Fin 4} (h : (Graph squareChord).Adj a b) :
    (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 2) ∨
      (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 1) ∨ (a = 3 ∧ b = 2) ∨ (a = 0 ∧ b = 3) ∨
      (a = 2 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;>
    simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h ⊢

/-- In `squareChordPoint`, edges at `0` meet other edges only at shared ends. -/
private theorem squareChord_segments_0 (w x y : Fin 4)
    (hvw : (Graph squareChord).Adj 0 w) (hxy : (Graph squareChord).Adj x y)
    (hne : ({0, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squareChordPoint 0) (squareChordPoint w) ∩
      SimpleGraph.Segment (squareChordPoint x) (squareChordPoint y) ⊆
      ({squareChordPoint 0, squareChordPoint w} : Set (ℝ × ℝ)) ∩
        {squareChordPoint x, squareChordPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases squareChord_adj_cases hvw with ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)

/-- In `squareChordPoint`, edges at `1` meet other edges only at shared ends. -/
private theorem squareChord_segments_1 (w x y : Fin 4)
    (hvw : (Graph squareChord).Adj 1 w) (hxy : (Graph squareChord).Adj x y)
    (hne : ({1, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squareChordPoint 1) (squareChordPoint w) ∩
      SimpleGraph.Segment (squareChordPoint x) (squareChordPoint y) ⊆
      ({squareChordPoint 1, squareChordPoint w} : Set (ℝ × ℝ)) ∩
        {squareChordPoint x, squareChordPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases squareChord_adj_cases hvw with ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ |
      ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- In `squareChordPoint`, edges at `2` meet other edges only at shared ends. -/
private theorem squareChord_segments_2 (w x y : Fin 4)
    (hvw : (Graph squareChord).Adj 2 w) (hxy : (Graph squareChord).Adj x y)
    (hne : ({2, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squareChordPoint 2) (squareChordPoint w) ∩
      SimpleGraph.Segment (squareChordPoint x) (squareChordPoint y) ⊆
      ({squareChordPoint 2, squareChordPoint w} : Set (ℝ × ℝ)) ∩
        {squareChordPoint x, squareChordPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases squareChord_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne

/-- In `squareChordPoint`, edges at `3` meet other edges only at shared ends. -/
private theorem squareChord_segments_3 (w x y : Fin 4)
    (hvw : (Graph squareChord).Adj 3 w) (hxy : (Graph squareChord).Adj x y)
    (hne : ({3, w} : Set (Fin 4)) ≠ {x, y}) :
    SimpleGraph.Segment (squareChordPoint 3) (squareChordPoint w) ∩
      SimpleGraph.Segment (squareChordPoint x) (squareChordPoint y) ⊆
      ({squareChordPoint 3, squareChordPoint w} : Set (ℝ × ℝ)) ∩
        {squareChordPoint x, squareChordPoint y} := by
  intro p ⟨⟨t, ht0, ht1, hp1, hp2⟩, ⟨s, hs0, hs1, hq1, hq2⟩⟩
  rcases squareChord_adj_cases hvw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ |
      ⟨h, -⟩ | ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases squareChord_adj_cases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd (Set.pair_comm _ _) hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      exfalso
      linarith
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
    · exact absurd rfl hne
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inl (Prod.ext (by linarith) (by linarith)),
        Or.inr (Prod.ext (by linarith) (by linarith))⟩
    · simp only [squareChordPoint] at hp1 hp2 hq1 hq2
      simp only [squareChordPoint, Set.mem_inter_iff, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨Or.inr (Prod.ext (by linarith) (by linarith)),
        Or.inl (Prod.ext (by linarith) (by linarith))⟩
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- `squareChord` is planar: in `squareChordPoint`, different edges meet only at shared ends. -/
private theorem squareChord_planar : (Graph squareChord).IsPlanar := by
  have hinj : Function.Injective squareChordPoint := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [squareChordPoint, Prod.ext_iff]
  refine Or.inr ⟨squareChordPoint, hinj, fun v w h => hinj.ne ((Graph squareChord).ne_of_adj h),
    fun v w x y hvw hxy hne => ?_⟩
  fin_cases v
  · exact squareChord_segments_0 w x y hvw hxy hne
  · exact squareChord_segments_1 w x y hvw hxy hne
  · exact squareChord_segments_2 w x y hvw hxy hne
  · exact squareChord_segments_3 w x y hvw hxy hne

/-- The triangle is maximal planar: it is planar and complete, so no edge can be added. -/
private theorem triangle_wellFormed : WellFormed triangle := by
  refine ⟨by unfold HamiltonianCycleUndirected.WellFormed; decide, triangle_planar, ?_⟩
  intro u v huv hnot
  exfalso
  apply hnot
  fin_cases u <;> fin_cases v <;> simp_all [Graph, Cslib.Complexity.Karp.edgeGraph]

/-- Adding the diagonal `0 - 2` to the square gives the square with that diagonal. -/
private theorem square_sup_edge : Graph square ⊔ edge 0 2 = Graph squareChord := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [edge_adj, Graph, Cslib.Complexity.Karp.edgeGraph]

/-- The square is not maximal planar: the diagonal `0 - 2` can be added in its drawing. -/
private theorem square_not_wellFormed : ¬ WellFormed square := by
  rintro ⟨-, -, h⟩
  refine h 0 2 (by decide) (by simp [Graph, Cslib.Complexity.Karp.edgeGraph]) ?_
  rw [square_sup_edge]
  exact squareChord_planar

/-- `triangle` is feasible, with the Hamiltonian cycle `0, 1, 2, 0`. -/
private theorem triangle_feasible : HamiltonianCycleUndirectedFeasible triangle := by
  have h01 : (Graph triangle).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph triangle).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h20 : (Graph triangle).Adj 2 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨le_rfl, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h20 .nil)), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- `square` is feasible, with the Hamiltonian cycle `0, 1, 2, 3, 0`. -/
private theorem square_feasible : HamiltonianCycleUndirectedFeasible square := by
  have h01 : (Graph square).Adj 0 1 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h12 : (Graph square).Adj 1 2 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h23 : (Graph square).Adj 2 3 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  have h30 : (Graph square).Adj 3 0 := by
    simp [Graph, Cslib.Complexity.Karp.edgeGraph]
  refine ⟨by decide, fun _ => ⟨0, .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil))), ?_⟩⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- The decision problem accepts the encoding of the triangle. -/
example : hamiltonianCircuitMaximalPlanarDec (bitEncode triangle) = true := by
  simp [hamiltonianCircuitMaximalPlanarDec, bitDecode_bitEncode, triangle_wellFormed,
    triangle_feasible]

/-- It rejects the square, which is Hamiltonian and planar but not maximal planar: only well
formedness rejects it. -/
example : (Graph square).IsPlanar ∧ HamiltonianCycleUndirectedFeasible square ∧
    hamiltonianCircuitMaximalPlanarDec (bitEncode square) = false :=
  ⟨square_planar, square_feasible, by
    simp [hamiltonianCircuitMaximalPlanarDec, bitDecode_bitEncode, square_not_wellFormed]⟩

/-- Malformed: the underlying HAMILTONIAN CIRCUIT instance has an edge listed twice. -/
example : ¬ WellFormed (3, [(0, 1), (0, 1), (1, 2), (2, 0)]) := fun h =>
  absurd h.1 (by unfold HamiltonianCycleUndirected.WellFormed; decide)

/-- A lone continuation bit is a truncated instance encoding. -/
example : hamiltonianCircuitMaximalPlanarDec [true] = false := by
  have h : bitDecode (α := HamiltonianCycleUndirectedInstance) [true] = none := rfl
  simp [hamiltonianCircuitMaximalPlanarDec, h]

end MetaMathlibExt.Complexity.NPComplete.HamiltonianCircuitMaximalPlanar
