/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.PlanarHamiltonianCompletionDefs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

namespace MetaMathlibExt.Complexity.NPComplete.PlanarHamiltonianCompletion

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- The decision problem accepts exactly the encodings of well-formed feasible instances. -/
example (i : PlanarHamiltonianCompletionInstance) :
    planarHamiltonianCompletionDec (bitEncode i) = true ↔
      WellFormed i ∧ PlanarHamiltonianCompletionFeasible i := by
  simp [planarHamiltonianCompletionDec, bitDecode_bitEncode]

open SimpleGraph

/-- Every graph on two vertices is drawn without crossings on a line. -/
private theorem isPlanar_two (G : SimpleGraph (Fin 2)) : G.IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℝ), 0), ?_, ?_, ?_⟩
  · intro a b h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact Fin.ext h
  · intro v w hvw h
    simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact G.ne_of_adj hvw (Fin.ext h)
  · intro v w x y hvw hxy hne
    exfalso
    apply hne
    have h1 := G.ne_of_adj hvw
    have h2 := G.ne_of_adj hxy
    simp only [ne_eq, Fin.ext_iff] at h1 h2
    have := v.isLt; have := w.isLt; have := x.isLt; have := y.isLt
    ext z
    have := z.isLt
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff]
    omega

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

/-- The complete graph `K₄` is planar: in the drawing `k4Point`, two different edges meet only at
a shared end. -/
private theorem k4_planar : (⊤ : SimpleGraph (Fin 4)).IsPlanar := by
  refine Or.inr ⟨k4Point, ?_, ?_, ?_⟩
  · intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [k4Point, Prod.ext_iff]
  · intro v w hvw h
    have hne : v ≠ w := hvw
    fin_cases v <;> fin_cases w <;> simp_all [k4Point, Prod.ext_iff]
  · intro v w x y hvw hxy hne
    rw [top_adj] at hvw hxy
    fin_cases v
    · exact k4_segments_0 w x y hvw hxy hne
    · exact k4_segments_1 w x y hvw hxy hne
    · exact k4_segments_2 w x y hvw hxy hne
    · exact k4_segments_3 w x y hvw hxy hne

/-- Four vertices and no edges. -/
private abbrev empty4 : PlanarHamiltonianCompletionInstance := ([0, 1, 2, 3], [])

/-- A graph without edges is planar: put its vertices on a line. -/
private theorem empty4_planar : (Graph empty4).IsPlanar := by
  refine Or.inr ⟨fun v => ((v : ℝ), 0), fun a b h => ?_, fun v w h => ?_, fun v w x y h => ?_⟩
  · simp only [Prod.mk.injEq, and_true, Nat.cast_inj] at h
    exact Fin.ext h
  all_goals simp [Graph, Cslib.Complexity.Karp.edgeGraph] at h

/-- Adding all six edges gives `K₄`, which is planar and has the Hamiltonian cycle
`0, 1, 2, 3, 0`. -/
private theorem empty4_feasible : PlanarHamiltonianCompletionFeasible empty4 := by
  refine ⟨(⊤ : SimpleGraph (Fin 4)), le_top, k4_planar, (0 : Fin 4),
    .cons ((top_adj 0 1).2 (by decide)) (.cons ((top_adj 1 2).2 (by decide))
      (.cons ((top_adj 2 3).2 (by decide)) (.cons ((top_adj 3 0).2 (by decide)) .nil))), ?_⟩
  refine Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr ⟨?_, by simp⟩
  simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff]

/-- Two vertices joined by an edge. -/
private abbrev edge2 : PlanarHamiltonianCompletionInstance := ([0, 1], [(0, 1)])

/-- A Hamiltonian cycle needs at least three vertices, so no completion of a two-vertex graph
has one. -/
private theorem edge2_infeasible : ¬ PlanarHamiltonianCompletionFeasible edge2 := by
  rintro ⟨H, -, -, v, p, hp⟩
  have h3 := hp.isCycle.three_le_length
  have := List.Nodup.length_le_card hp.isCycle.support_nodup
  simp at this
  omega

/-- The decision problem accepts the encoding of `empty4`. -/
example : planarHamiltonianCompletionDec (bitEncode empty4) = true := by
  have hw : WellFormed empty4 := ⟨by decide, by decide, empty4_planar⟩
  simp [planarHamiltonianCompletionDec, bitDecode_bitEncode, hw, empty4_feasible]

/-- It rejects the encoding of the well-formed instance `edge2`. -/
example : WellFormed edge2 ∧ planarHamiltonianCompletionDec (bitEncode edge2) = false := by
  refine ⟨⟨by decide, by decide, isPlanar_two _⟩, ?_⟩
  simp [planarHamiltonianCompletionDec, bitDecode_bitEncode, edge2_infeasible]

/-- Malformed: a vertex list that is not `[0, 1, 2, 3]`, or an edge listed in both orientations;
the first instance is feasible. -/
example : PlanarHamiltonianCompletionFeasible (([1, 0, 2, 3], []) :
      PlanarHamiltonianCompletionInstance) ∧
    ¬ WellFormed (([1, 0, 2, 3], []) : PlanarHamiltonianCompletionInstance) ∧
    ¬ WellFormed (([0, 1], [(0, 1), (1, 0)]) : PlanarHamiltonianCompletionInstance) :=
  ⟨empty4_feasible, fun h => absurd h.1 (by decide), fun h => absurd h.2.1 (by decide)⟩

/-- A lone continuation bit is a truncated instance encoding. -/
example : planarHamiltonianCompletionDec [true] = false := by
  have h : bitDecode (α := PlanarHamiltonianCompletionInstance) [true] = none := rfl
  simp [planarHamiltonianCompletionDec, h]

end MetaMathlibExt.Complexity.NPComplete.PlanarHamiltonianCompletion
