/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DisjointConnectingPathsDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DisjointConnectingPathsInstance) :
    disjointConnectingPathsDec (bitEncode i) = true ↔
      WellFormed i ∧ DisjointConnectingPathsFeasible i := by
  simp [disjointConnectingPathsDec, bitDecode_bitEncode]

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

/-- Edges `0 - 1` and `2 - 3` with the pairs `(0, 1)` and `(2, 3)`. -/
private abbrev twoEdges : DisjointConnectingPathsInstance := (4, [(0, 1), (2, 3)], [(0, 1), (2, 3)])

/-- The single edge `0 - 1` with the pairs `(0, 1)` and `(2, 3)`. -/
private abbrev far : DisjointConnectingPathsInstance := (4, [(0, 1)], [(0, 1), (2, 3)])

/-- The two edges are the two paths. -/
private theorem twoEdges_feasible : DisjointConnectingPathsFeasible twoEdges := by
  have h01 : (Graph twoEdges).Adj 0 1 := (adj_iff _ _ _).2 (by decide)
  have h23 : (Graph twoEdges).Adj 2 3 := (adj_iff _ _ _).2 (by decide)
  refine ⟨fun j => if (j : ℕ) = 0 then ⟨0, 1, h01.toWalk⟩ else ⟨2, 3, h23.toWalk⟩,
    fun j => ?_, fun j l hjl => ?_⟩
  · fin_cases j
    · exact ⟨rfl, rfl, h01.isPath_toWalk⟩
    · exact ⟨rfl, rfl, h23.isPath_toWalk⟩
  · refine List.disjoint_left.mpr fun a ha hb => ?_
    fin_cases j <;> fin_cases l <;> simp_all <;> omega

/-- No edge leaves `2`, so no path joins `2` to `3`. -/
private theorem far_infeasible : ¬ DisjointConnectingPathsFeasible far := by
  rintro ⟨paths, hp, -⟩
  obtain ⟨h1, h2, -⟩ := hp ⟨1, by decide⟩
  generalize paths ⟨1, by decide⟩ = q at h1 h2
  obtain ⟨u, v, p⟩ := q
  simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at h1 h2
  obtain ⟨w, hw, -⟩ := first_adj p (fun e => by subst e; omega)
  have := ((adj_iff _ _ _).1 hw).2
  simp [h1] at this

/-- The decision problem accepts the encoding of `twoEdges`. -/
example : disjointConnectingPathsDec (bitEncode twoEdges) = true := by
  have hw : WellFormed twoEdges := by unfold WellFormed; decide
  simp [disjointConnectingPathsDec, bitDecode_bitEncode, hw, twoEdges_feasible]

/-- It rejects the encoding of the well-formed instance `far`. -/
example : WellFormed far ∧ disjointConnectingPathsDec (bitEncode far) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [disjointConnectingPathsDec, bitDecode_bitEncode, far_infeasible]

/-- Malformed: the pair `(0, 0)` repeats its vertex. The one-vertex path is a path from `0` to
`0`, so the feasibility predicate alone accepts the instance. -/
example : DisjointConnectingPathsFeasible (1, [], [(0, 0)]) ∧
    ¬ WellFormed ((1, [], [(0, 0)]) : DisjointConnectingPathsInstance) :=
  ⟨⟨fun _ => ⟨0, 0, .nil⟩, fun j => by fin_cases j; exact ⟨rfl, rfl, .nil⟩,
    fun j l h => by fin_cases j; fin_cases l; exact absurd rfl h⟩, by unfold WellFormed; decide⟩

/-- Malformed: two pairs sharing the vertex `1`, an edge listed in both orientations, and a
pair naming the vertex `5` outside the graph. -/
example : ¬ WellFormed ((3, [(0, 1), (1, 2)], [(0, 1), (1, 2)]) : DisjointConnectingPathsInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], [(0, 1)]) : DisjointConnectingPathsInstance) ∧
    ¬ WellFormed ((2, [(0, 1)], [(0, 5)]) : DisjointConnectingPathsInstance) := by
  unfold WellFormed; decide

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : disjointConnectingPathsDec [true] = false := by
  have h : bitDecode (α := DisjointConnectingPathsInstance) [true] = none := rfl
  simp [disjointConnectingPathsDec, h]

end MetaMathlibExt.Complexity.NPComplete.DisjointConnectingPaths
