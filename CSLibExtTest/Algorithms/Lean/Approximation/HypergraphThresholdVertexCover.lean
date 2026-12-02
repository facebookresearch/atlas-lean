/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

/-! # Tests for inclusive threshold rounding and ordered greedy pruning -/

@[expose] public section

namespace Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover

open scoped BigOperators

private def leftEdge : Finset (Fin 6) := {0, 1, 2, 3}
private def rightEdge : Finset (Fin 6) := {2, 3, 4, 5}
private def conflicts : Finset (Finset (Fin 6)) := {leftEdge, rightEdge}
private def scan : List (Fin 6) := [0, 1, 2, 3, 4, 5]
private noncomputable def quarter (_ : Fin 6) : ℝ := 1 / 4

-- Charge one unit per incident edge, so the LP objective adds the two edge sums.
private noncomputable def weight (v : Fin 6) : ℝ :=
  coverIndicator leftEdge v + coverIndicator rightEdge v

private theorem objective_edges (y : Fin 6 → ℝ) :
    lpObjective weight y = (∑ v ∈ leftEdge, y v) + ∑ v ∈ rightEdge, y v := by
  simp [lpObjective, weight, coverIndicator, add_mul, Finset.sum_add_distrib, ite_mul]

private theorem four_uniform : ∀ e ∈ conflicts, e.card = 4 := by decide

private theorem feasible : IsFractionalCover conflicts quarter := by
  refine ⟨fun v => by norm_num [quarter], fun e he => ?_⟩
  norm_num [quarter, Finset.sum_const, four_uniform e he]

private theorem optimal : IsOptimalFractionalCover conflicts weight quarter := by
  refine ⟨feasible, fun y hy => ?_⟩
  rw [objective_edges, objective_edges]
  have left := hy.2 leftEdge (by simp [conflicts])
  have right := hy.2 rightEdge (by simp [conflicts])
  have hl : leftEdge.card = 4 := by decide
  have hr : rightEdge.card = 4 := by decide
  norm_num [quarter, Finset.sum_const, hl, hr] at ⊢
  simpa only [one_add_one_eq_two] using add_le_add left right

private theorem rounded : thresholdSet quarter 4 = Finset.univ := by
  simp [thresholdSet, quarter]

private theorem kept : greedyPrune conflicts scan = {0, 2} := by decide

-- The vertex 0 witnessed a new edge when it was kept, but is redundant at the end.
example : IsVertexCover conflicts ({2} : Finset (Fin 6)) := by
  unfold IsVertexCover
  decide

example : coverWeight weight (greedyPrune conflicts scan) = 3 ∧
    coverWeight weight (thresholdSet quarter 4) = 8 ∧
    coverWeight weight (greedyPrune conflicts scan) <
      coverWeight weight (thresholdSet quarter 4) := by
  rw [kept, rounded]
  have hu : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [hu]
  norm_num [coverWeight, weight, coverIndicator, leftEdge, rightEdge, Finset.sum_insert]

example : IsVertexCover conflicts (greedyPrune conflicts scan) ∧
    ∀ C, IsVertexCover conflicts C → coverWeight weight (greedyPrune conflicts scan) ≤
      4 * coverWeight weight C := by
  refine greedyPrune_four_approx (fun e he => (four_uniform e he).le) ?_ optimal ?_
  · intro v
    unfold weight coverIndicator
    split_ifs <;> norm_num
  · rw [rounded]
    decide

-- A single four-vertex edge: the constant quarter vector is LP-optimal, but rounds to all four.
example :
    let E : Finset (Finset (Fin 4)) := {Finset.univ}
    let w : Fin 4 → ℝ := fun _ => 1
    let x : Fin 4 → ℝ := fun _ => 1 / 4
    IsOptimalFractionalCover E w x ∧ lpObjective w x = 1 ∧
      thresholdSet x 4 = Finset.univ ∧ (thresholdSet x 4).card = 4 ∧
      coverWeight w (thresholdSet x 4) = 4 ∧
      (∃ C, IsVertexCover E C ∧ coverWeight w C = 1) ∧
      ∀ C, IsVertexCover E C → 1 ≤ coverWeight w C := by
  simpa using singleEdge_tight (k := 4) (by decide)

-- No edges and one empty edge are different: only the latter makes the LP infeasible.
example (w : Fin 4 → ℝ) : IsVertexCover (∅ : Finset (Finset (Fin 4))) ∅ ∧
    coverWeight w ∅ = 0 ∧ greedyPrune ∅ ([1, 1, 3] : List (Fin 4)) = ∅ := by
  simp [IsVertexCover, coverWeight, greedyPrune]

example (x : Fin 4 → ℝ) : ¬ IsFractionalCover {∅} x := by
  intro h
  have hempty := h.2 ∅ (Finset.mem_singleton_self _)
  norm_num at hempty

end Cslib.Algorithms.Lean.Approximation.HypergraphThresholdVertexCover
