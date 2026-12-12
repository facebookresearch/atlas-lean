/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DirectedSubgraphIsomorphismAcyclicTreeDefs
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace MetaMathlibExt.Complexity.NPComplete.DirectedSubgraphIsomorphismAcyclicTree

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DirectedSubgraphIsomorphismAcyclicTreeInstance) :
    directedSubgraphIsomorphismAcyclicTreeDec (bitEncode i) = true ↔
      WellFormed i ∧ DirectedSubgraphIsomorphismAcyclicTreeFeasible i := by
  simp [directedSubgraphIsomorphismAcyclicTreeDec, bitDecode_bitEncode]

/-- The edge list `[(0, 1)]` on two vertices is the path graph, a tree. -/
private theorem arc_isTree : (Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)]).IsTree := by
  have h : Cslib.Complexity.Karp.edgeGraph 2 [(0, 1)] = SimpleGraph.pathGraph 2 := by
    ext u v
    simp only [Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj,
      SimpleGraph.pathGraph_adj]
    fin_cases u <;> fin_cases v <;> decide
  rw [h]
  exact SimpleGraph.isTree_pathGraph_add_one 1

/-- `G` and `H` both the arc `0 → 1`. -/
private abbrev same : DirectedSubgraphIsomorphismAcyclicTreeInstance := (2, [(0, 1)], 2, [(0, 1)])

/-- `G` without arcs, `H` the arc `0 → 1`. -/
private abbrev empty : DirectedSubgraphIsomorphismAcyclicTreeInstance := (2, [], 2, [(0, 1)])

/-- `same` is well formed: the order `0, 1` makes `G` acyclic. -/
private theorem same_wellFormed : WellFormed same :=
  ⟨by unfold IsArcList; decide, by unfold IsArcList; decide, ⟨[0, 1], List.Perm.refl _, by decide⟩,
    by decide, arc_isTree⟩

/-- `empty` is well formed. -/
private theorem empty_wellFormed : WellFormed empty :=
  ⟨by unfold IsArcList; decide, by unfold IsArcList; decide, ⟨[0, 1], List.Perm.refl _, by simp⟩,
    by decide, arc_isTree⟩

/-- The identity maps `H` onto `G`. -/
private theorem same_feasible : DirectedSubgraphIsomorphismAcyclicTreeFeasible same :=
  ⟨id, Function.injective_id, fun a ha h₁ h₂ => by
    simp only [List.mem_singleton] at ha
    subst ha
    simp⟩

/-- The arc of `H` needs an arc of `G`, which has none. -/
private theorem empty_infeasible : ¬ DirectedSubgraphIsomorphismAcyclicTreeFeasible empty := by
  rintro ⟨f, -, hf⟩
  simpa using hf (0, 1) (by simp) (by decide) (by decide)

/-- The decision problem accepts the encoding of `same`. -/
example : directedSubgraphIsomorphismAcyclicTreeDec (bitEncode same) = true := by
  simp [directedSubgraphIsomorphismAcyclicTreeDec, bitDecode_bitEncode, same_wellFormed,
    same_feasible]

/-- It rejects the encoding of the well-formed instance `empty`. -/
example : WellFormed empty ∧
    directedSubgraphIsomorphismAcyclicTreeDec (bitEncode empty) = false :=
  ⟨empty_wellFormed, by
    simp [directedSubgraphIsomorphismAcyclicTreeDec, bitDecode_bitEncode, empty_infeasible]⟩

/-- Arcs keep their direction: the reversed arc `1 → 0` of `G` hosts `0 → 1` only through the
swap. -/
example : DirectedSubgraphIsomorphismAcyclicTreeFeasible (2, [(1, 0)], 2, [(0, 1)]) :=
  ⟨fun v => ⟨1 - v, by omega⟩, by decide, fun a ha h₁ h₂ => by
    simp only [List.mem_singleton] at ha
    subst ha
    simp⟩

/-- Malformed: `G` has the cycle `0 → 1 → 0`, so no vertex order makes it acyclic. The identity
still maps `H` into it, so the feasibility predicate alone accepts the instance. -/
example : DirectedSubgraphIsomorphismAcyclicTreeFeasible (2, [(0, 1), (1, 0)], 2, [(0, 1)]) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2, [(0, 1)]) :
      DirectedSubgraphIsomorphismAcyclicTreeInstance) := by
  refine ⟨⟨id, Function.injective_id, fun a ha h₁ h₂ => ?_⟩, ?_⟩
  · simp only [List.mem_singleton] at ha
    subst ha
    simp
  · rintro ⟨-, -, ⟨order, -, h⟩, -⟩
    have h₁ := h (0, 1) (by simp)
    have h₂ := h (1, 0) (by simp)
    simp only at h₁ h₂
    omega

/-- Malformed: an arc of `H` to the vertex `5` outside it imposes nothing, so the feasibility
predicate alone accepts the instance. -/
example : DirectedSubgraphIsomorphismAcyclicTreeFeasible (1, [], 1, [(0, 5)]) ∧
    ¬ WellFormed ((1, [], 1, [(0, 5)]) : DirectedSubgraphIsomorphismAcyclicTreeInstance) :=
  ⟨⟨id, Function.injective_id, fun a ha h₁ h₂ => by
    simp only [List.mem_singleton] at ha
    subst ha
    exact absurd h₂ (by decide)⟩, fun h => absurd h.2.1 (by unfold IsArcList; decide)⟩

/-- Malformed: `H` has the antiparallel arcs `0 → 1` and `1 → 0`. -/
example : ¬ WellFormed ((2, [(0, 1)], 2, [(0, 1), (1, 0)]) :
    DirectedSubgraphIsomorphismAcyclicTreeInstance) :=
  fun h => absurd (h.2.2.2.1 (0, 1) (by simp)) (by simp)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : directedSubgraphIsomorphismAcyclicTreeDec [true] = false := by
  have h : bitDecode (α := DirectedSubgraphIsomorphismAcyclicTreeInstance) [true] = none := rfl
  simp [directedSubgraphIsomorphismAcyclicTreeDec, h]

end MetaMathlibExt.Complexity.NPComplete.DirectedSubgraphIsomorphismAcyclicTree
