/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.AcyclicColoringDefs

namespace MetaMathlibExt.Complexity.NPComplete.AcyclicColoring

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open MathlibExt.GraphTheory.AcyclicChromaticMaxDegreeErdosProblem797Wanted (IsAcyclicColoring)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphColoringInstance) :
    acyclicColoringDec (bitEncode i) = true ↔ WellFormed i ∧ AcyclicColoringFeasible i := by
  simp [acyclicColoringDec, bitDecode_bitEncode]

/-- The path `0 - 1 - 2` with two colors. -/
private abbrev p3 : GraphColoringInstance := (3, [(0, 1), (1, 2)], 2)

/-- The 4-cycle `0 - 1 - 2 - 3 - 0` with two colors. -/
private abbrev c4 : GraphColoringInstance := (4, [(0, 1), (1, 2), (2, 3), (0, 3)], 2)

private theorem p3_graph : Graph p3 = SimpleGraph.pathGraph 3 := by
  ext u v
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
    SimpleGraph.pathGraph_adj]
  fin_cases u <;> fin_cases v <;> decide

/-- On a forest every proper coloring is acyclic: here `0, 1, 0` on the path. -/
private theorem p3_feasible : AcyclicColoringFeasible p3 := by
  have hacyc : (Graph p3).IsAcyclic := by
    rw [p3_graph]; exact ((SimpleGraph.isTree_pathGraph (n := 3)).2 (by decide)).2
  refine ⟨fun v => if v = 1 then 1 else 0, fun u v h => ?_, fun i j => hacyc.induce _⟩
  rw [p3_graph, SimpleGraph.pathGraph_adj] at h
  fin_cases u <;> fin_cases v <;> simp_all

private theorem c4_adj (u v : Fin 4)
    (he : ((u : ℕ), (v : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)] ∨
      ((v : ℕ), (u : ℕ)) ∈ [(0, 1), (1, 2), (2, 3), (0, 3)]) (hne : u ≠ v) :
    (Graph c4).Adj u v := by
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj]
  exact ⟨hne, he⟩

/-- The path `0 - 1 - 2` around one side of the 4-cycle. -/
private def c4WalkA : (Graph c4).Walk 0 2 :=
  .cons (c4_adj 0 1 (by decide) (by decide)) (.cons (c4_adj 1 2 (by decide) (by decide)) .nil)

/-- The path `0 - 3 - 2` around the other side of the 4-cycle. -/
private def c4WalkB : (Graph c4).Walk 0 2 :=
  .cons (c4_adj 0 3 (by decide) (by decide)) (.cons (c4_adj 3 2 (by decide) (by decide)) .nil)

/-- The 4-cycle has two distinct paths from `0` to `2`, so it is not acyclic. -/
private theorem c4_not_isAcyclic : ¬ (Graph c4).IsAcyclic := by
  intro h
  have hp : c4WalkA.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
  have hq : c4WalkB.IsPath := by rw [SimpleGraph.Walk.isPath_def]; decide
  have := congrArg (fun r : (Graph c4).Path 0 2 => r.1.support)
    ((h.subsingleton_path 0 2).elim ⟨c4WalkA, hp⟩ ⟨c4WalkB, hq⟩)
  change c4WalkA.support = c4WalkB.support at this
  exact absurd this (by decide)

/-- Every proper 2-coloring of the 4-cycle puts all four vertices into the two color classes,
which then induce the whole cycle: the 4-cycle has no acyclic 2-coloring. -/
private theorem c4_infeasible : ¬ AcyclicColoringFeasible c4 := by
  rintro ⟨f, -, hacyc⟩
  have hmem : ∀ v, v ∈ {v | f v = 0 ∨ f v = 1} := fun v => by
    rcases Fin.exists_fin_two.1 ⟨f v, rfl⟩ with h | h <;> simp [h]
  exact c4_not_isAcyclic ((hacyc 0 1).comap
    ⟨fun v => ⟨v, hmem v⟩, fun h => h⟩ fun _ _ h => congrArg Subtype.val h)

/-- The decision problem accepts the path `0 - 1 - 2` with two colors. -/
example : acyclicColoringDec (bitEncode p3) = true := by
  have hw : WellFormed p3 := ⟨by unfold GraphColoring.WellFormed; decide, by decide⟩
  simp [acyclicColoringDec, bitDecode_bitEncode, hw, p3_feasible]

/-- The 4-cycle is properly 2-colorable, yet the decision problem rejects it with two colors:
the two color classes induce a cycle. -/
example : GraphColoringFeasible c4 ∧ acyclicColoringDec (bitEncode c4) = false := by
  have hw : WellFormed c4 := ⟨by unfold GraphColoring.WellFormed; decide, by decide⟩
  refine ⟨⟨SimpleGraph.Coloring.mk (fun v => ⟨(v : ℕ) % 2, Nat.mod_lt _ (by decide)⟩)
    fun {u v} h => ?_⟩, by simp [acyclicColoringDec, bitDecode_bitEncode, hw, c4_infeasible]⟩
  simp only [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj] at h
  fin_cases u <;> fin_cases v <;> simp_all

/-- An instance with `K = 0` and no vertices is feasible (the empty coloring), but the instance
must have `0 < K`. -/
example : AcyclicColoringFeasible ((0, [], 0) : GraphColoringInstance) ∧
    ¬ WellFormed ((0, [], 0) : GraphColoringInstance) :=
  ⟨⟨Fin.elim0, fun u => Fin.elim0 u, fun i => Fin.elim0 i⟩, fun h => absurd h.2 (by decide)⟩

/-- A self-loop is malformed for the underlying GRAPH COLORING instance. -/
example : ¬ WellFormed ((1, [(0, 0)], 1) : GraphColoringInstance) := fun h =>
  absurd h.1 (by unfold GraphColoring.WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : acyclicColoringDec [true] = false := by
  have h : bitDecode (α := GraphColoringInstance) [true] = none := rfl
  simp [acyclicColoringDec, h]

end MetaMathlibExt.Complexity.NPComplete.AcyclicColoring
