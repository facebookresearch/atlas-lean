/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Graph.MSTSensitivity
import all Init.Data.List.Sort.Basic
import Mathlib.Tactic

/-! Constrained optima strictly above the MST cost, a zero-cost exchange of parallel
records, a bridge with no replacement, and an inadmissible self-loop. -/

namespace Cslib.Algorithms.Lean.Kruskal.SensitivityTests

open UnionFind

private def g : Graph 4 := ⟨[⟨0, 1, 1⟩, ⟨1, 2, 3⟩, ⟨0, 2, 8⟩, ⟨2, 3, 5⟩, ⟨0, 1, 1⟩, ⟨0, 0, 0⟩]⟩
private def a : WeightedEdge 4 := ⟨0, 0, 1, 1⟩
private def b : WeightedEdge 4 := ⟨1, 1, 2, 3⟩
private def c : WeightedEdge 4 := ⟨2, 0, 2, 8⟩
private def bridge : WeightedEdge 4 := ⟨3, 2, 3, 5⟩
private def twin : WeightedEdge 4 := ⟨4, 0, 1, 1⟩
private def loop : WeightedEdge 4 := ⟨5, 0, 0, 0⟩
private abbrev tree := [a, b, bridge]

private theorem picked : kruskal g = tree := by
  have sort : orderedEdges g = [loop, a, twin, b, bridge, c] := by
    norm_num [g, a, twin, b, bridge, c, loop, orderedEdges, validEdges, validEdgesFrom,
      decodeAt, sortEdges, List.mergeSort, KeyLE, WeightedEdge.key, keyLEDecidable]
  have init (u v : Fin 4) : Equivalent (initialForest 4) u v ↔ u = v := by
    exact fold_union_iff_connected ([] : List (WeightedEdge 4)) u v
  simp only [kruskal, sort, scan, State.step]
  norm_num [equivalent_union_iff, init, tree, a, b, c, bridge, twin, loop]

private theorem spans : IsSpanningForest g tree := picked ▸ kruskal_isSpanningForest g
private theorem minimal (U) (hu : IsSpanningForest g U) : totalWeight tree ≤ totalWeight U :=
  picked ▸ kruskal_minimal g U hu

private theorem valid : validEdges g = [a, b, c, bridge, twin, loop] := by decide

local macro "edge_set" : tactic => `(tactic| (
  try simp only [fundamentalPathEdges, show Connected tree c.source c.target by
    simp [tree, a, b, c, bridge, Connected, ConnectedRev],
    show Connected tree twin.source twin.target by
      simp [tree, a, b, bridge, twin, Connected, ConnectedRev],
    ite_true]
  ext x
  simp only [fundamentalPathEdges, cutReplacements, valid, Finset.mem_filter,
    List.mem_toFinset, tree, List.mem_cons, List.not_mem_nil, or_false, Finset.mem_insert,
    Finset.mem_singleton, Finset.notMem_empty]
  by_cases rec : x = a ∨ x = b ∨ x = c ∨ x = bridge ∨ x = twin ∨ x = loop
  · rcases rec with h | h | h | h | h | h <;> subst x <;>
      simp [a, b, c, bridge, twin, loop, Connected, ConnectedRev]
  · tauto))

-- Forcing the weight-eight chord removes the weight-three tree edge, not the
-- weight-five bridge elsewhere in the tree. The exact optimum moves from 9 to 14.
example : totalWeight tree = 9 ∧
    IsLeast {w | ∃ U, IsSpanningForest g U ∧ c ∈ U ∧ totalWeight U = w} 14 := by
  have path : fundamentalPathEdges tree c.source c.target = {a, b} := by edge_set
  have h := forced_edge_optimum (e := c) (f := b) spans minimal (by decide) (by decide)
    (by rw [path]; simp) (by rw [path]; simp [a, b])
  exact ⟨by decide, h.2.2⟩

example : cutReplacements g tree b = {c} ∧
    IsLeast {w | ∃ U, IsSpanningForest g U ∧ b ∉ U ∧ totalWeight U = w} 14 := by
  have cut : cutReplacements g tree b = {c} := by edge_set
  have h := forbidden_edge_optimum (f := b) (e := c) spans minimal (by decide)
    (by rw [cut]; simp) (by rw [cut]; simp)
  exact ⟨cut, h.2.2.2⟩

-- Distinct ordinals, identical endpoints and weights: forcing the parallel record
-- and forbidding the selected one both preserve the minimum cost.
example : a ≠ twin ∧ IsLeast {w | ∃ U, IsSpanningForest g U ∧ twin ∈ U ∧ totalWeight U = w} 9 ∧
    IsLeast {w | ∃ U, IsSpanningForest g U ∧ a ∉ U ∧ totalWeight U = w} 9 := by
  have path : fundamentalPathEdges tree twin.source twin.target = {a} := by edge_set
  have cut : cutReplacements g tree a = {twin, c} := by edge_set
  have forced := forced_edge_optimum (e := twin) (f := a) spans minimal (by decide) (by decide)
    (by rw [path]; simp) (by rw [path]; simp)
  have forbidden := forbidden_edge_optimum (e := twin) (f := a) spans minimal (by decide)
    (by rw [cut]; simp) (by rw [cut]; simp [twin, c])
  exact ⟨by decide, forced.2.2, forbidden.2.2.2⟩

example : (¬ ∃ U, IsSpanningForest g U ∧ bridge ∉ U) ∧
    (¬ ∃ U, IsSpanningForest g U ∧ loop ∈ U) := by
  constructor
  · rw [exists_forest_avoiding_iff spans (by decide : bridge ∈ tree),
        show cutReplacements g tree bridge = ∅ by edge_set]
    simp
  · rw [exists_forest_containing_iff]; simp [loop]

-- A forest with a single edge has no path to a vertex in another component.
example : fundamentalPathEdges [a] (0 : Fin 4) 3 = ∅ := by
  have no : ¬Connected [a] 0 3 := by simp [a, Connected, ConnectedRev]
  simp [fundamentalPathEdges, no]

end Cslib.Algorithms.Lean.Kruskal.SensitivityTests
