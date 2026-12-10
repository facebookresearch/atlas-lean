/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.GraphBurningDefs
import Mathlib.Tactic.FinCases

namespace MetaMathlibExt.Complexity.NPComplete.GraphBurning

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : GraphBurningInstance) :
    graphBurningDec (bitEncode i) = true ↔ WellFormed i ∧ GraphBurningFeasible i := by
  simp [graphBurningDec, bitDecode_bitEncode]

/-- Adjacency in the graph of an instance is membership of either orientation. -/
private theorem graph_adj (i : GraphBurningInstance) (u v : Fin i.1) :
    (Graph i).Adj u v ↔ u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ i.2.1 ∨ ((v : ℕ), (u : ℕ)) ∈ i.2.1) :=
  SimpleGraph.fromRel_adj _ _ _

/-- The path `0 - 1 - 2` with `K` rounds. -/
private abbrev p3 (K : ℕ) : GraphBurningInstance := (3, [(0, 1), (1, 2)], K)

/-- Lighting the middle of the path first burns everything within one step in two rounds. -/
private theorem p3_feasible : GraphBurningFeasible (p3 2) := by
  refine ⟨fun _ => 1, fun v => ⟨0, ?_⟩⟩
  change (Graph (p3 2)).edist 1 v ≤ ((1 : ℕ) : ℕ∞)
  fin_cases v
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (by rw [graph_adj]; decide)).le
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (by rw [graph_adj]; decide)).le

/-- The path burns in two rounds: accepted. -/
example : graphBurningDec (bitEncode (p3 2)) = true := by
  have hw : WellFormed (p3 2) := by unfold WellFormed; decide
  simp [graphBurningDec, bitDecode_bitEncode, hw, p3_feasible]

/-- In a graph without edges a source burns only itself, so two rounds burn at most two of three
isolated vertices: the well-formed instance is rejected. -/
example : WellFormed ((3, [], 2) : GraphBurningInstance) ∧
    graphBurningDec (bitEncode ((3, [], 2) : GraphBurningInstance)) = false := by
  have h : ¬ GraphBurningFeasible ((3, [], 2) : GraphBurningInstance) := by
    rintro ⟨x, hx⟩
    have hfar : ∀ a v : Fin 3, a ≠ v → (Graph ((3, [], 2) : GraphBurningInstance)).edist a v = ⊤ :=
      fun a v hav => SimpleGraph.edist_eq_top_of_not_reachable fun ⟨p⟩ => by
        cases p with
        | nil => exact hav rfl
        | cons hadj _ => simp [graph_adj] at hadj
    have pick : ∀ a b : Fin 3, ∃ v : Fin 3, a ≠ v ∧ b ≠ v := by decide
    obtain ⟨v, h0, h1⟩ := pick (x 0) (x 1)
    obtain ⟨j, hj⟩ := hx v
    have hne : x j ≠ v := by
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
      · exact h0
      · exact h1
    rw [hfar _ _ hne] at hj
    exact absurd hj (by simp)
  exact ⟨by unfold WellFormed; decide, by simp [graphBurningDec, bitDecode_bitEncode, h]⟩

/-- At least two rounds are required: one vertex burns in a single round, but `K = 1` is
malformed. -/
example : GraphBurningFeasible ((1, [], 1) : GraphBurningInstance) ∧
    ¬ WellFormed ((1, [], 1) : GraphBurningInstance) :=
  ⟨⟨fun _ => 0, fun v => ⟨0, by rw [Subsingleton.elim v 0]; simp⟩⟩,
    by unfold WellFormed; decide⟩

/-- The graph must have a vertex. -/
example : ¬ WellFormed ((0, [], 2) : GraphBurningInstance) := by unfold WellFormed; decide

/-- An edge listed in both directions is malformed, although its two vertices burn in two
rounds. -/
example : GraphBurningFeasible ((2, [(0, 1), (1, 0)], 2) : GraphBurningInstance) ∧
    ¬ WellFormed ((2, [(0, 1), (1, 0)], 2) : GraphBurningInstance) := by
  refine ⟨⟨fun j => ⟨j, j.isLt⟩, fun v => ⟨0, ?_⟩⟩, by unfold WellFormed; decide⟩
  change (Graph ((2, [(0, 1), (1, 0)], 2) : GraphBurningInstance)).edist 0 v ≤ ((1 : ℕ) : ℕ∞)
  fin_cases v
  · simp
  · exact (SimpleGraph.edist_eq_one_iff_adj.mpr (by rw [graph_adj]; decide)).le

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : graphBurningDec [true] = false := by
  have h : bitDecode (α := GraphBurningInstance) [true] = none := rfl
  simp [graphBurningDec, h]

end MetaMathlibExt.Complexity.NPComplete.GraphBurning
