/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.MaxPointTolerance
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open Set SimpleGraph

private theorem mem_centeredInterval (x : ℝ) : x ∈ Icc (x - 2) (x + 2) :=
  ⟨by linarith, by linarith⟩

private theorem fixedWidthIntervals_antichain (w : ℝ) (hw : 0 ≤ w) :
    IsAntichain (· ⊆ ·) (range fun x : ℝ ↦ Icc x (x + w)) := by
  rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ hne hsub
  have hxy := (Icc_subset_Icc_iff (show x ≤ x + w by linarith)).mp hsub
  have : x = y := by linarith [hxy.1, hxy.2]
  exact hne (by rw [this])

private theorem centeredIntervals_antichain :
    IsAntichain (· ⊆ ·) (range fun x : ℝ ↦ Icc (x - 2) (x + 2)) := by
  apply (fixedWidthIntervals_antichain 4 (by norm_num)).subset
  rintro _ ⟨x, rfl⟩
  have hend : x - 2 + 4 = x + 2 := by linarith
  exact ⟨x - 2, congrArg (Icc (x - 2)) hend⟩

private def centeredGraph : SimpleGraph ℝ :=
  pointIntervalGraph (fun x ↦ x - 2) (fun x ↦ x + 2) id

private theorem centeredGraph_adj {x y : ℝ} (hxy : x < y) (hgap : y ≤ x + 2) :
    centeredGraph.Adj x y := by
  apply (pointIntervalGraph_adj_iff_of_lt mem_centeredInterval hxy).mpr
  exact ⟨by linarith, hgap⟩

private theorem centeredGraph_endpoint : centeredGraph.Adj 0 2 :=
  centeredGraph_adj (by norm_num) (by norm_num)

private theorem centeredGraph_nonedge : ¬ centeredGraph.Adj 0 3 := by
  rw [centeredGraph, pointIntervalGraph_adj_iff]
  norm_num [mem_Icc]

private theorem centeredGraph_no_loop : ¬ centeredGraph.Adj 2 2 := centeredGraph.irrefl

private theorem spanningEdgeClient : centeredGraph.Adj 0 1 ∨ centeredGraph.Adj 1 2 :=
  pointIntervalGraph_adj_or_adj_of_spanning_edge mem_centeredInterval centeredIntervals_antichain
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) centeredGraph_endpoint

private theorem crossingEdgesClient :
    centeredGraph.Adj 0 1 ∨ centeredGraph.Adj 1 (5 / 2) :=
  pointIntervalGraph_adj_or_adj_of_crossing_edges mem_centeredInterval centeredIntervals_antichain
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 5 / 2)
    centeredGraph_endpoint (centeredGraph_adj (by norm_num) (by norm_num))
    (Or.inl (centeredGraph_adj (by norm_num) (by norm_num)))

private def pathLeft (v : Fin 5) : ℝ :=
  if v = 0 then -2 else if v = 1 then 1 else if v = 3 then -1 else 0

private def pathRight (v : Fin 5) : ℝ := pathLeft v + 4

private def pathPoint (v : Fin 5) : ℝ := v.val

private def pathGraph : SimpleGraph (Fin 5) :=
  pointIntervalGraph pathLeft pathRight pathPoint

private theorem mem_pathInterval (v : Fin 5) : pathPoint v ∈ Icc (pathLeft v) (pathRight v) := by
  fin_cases v <;> norm_num [pathPoint, pathLeft, pathRight, mem_Icc]

-- The middle pair is the only possible conclusion on this representation.
private theorem twoStepClient : pathGraph.Adj 1 3 := by
  have hproper : IsAntichain (· ⊆ ·) (range fun v ↦ Icc (pathLeft v) (pathRight v)) :=
    (fixedWidthIntervals_antichain 4 (by norm_num)).subset (by
      rintro _ ⟨v, rfl⟩
      exact ⟨pathLeft v, rfl⟩)
  have hadj : pathGraph.Adj 0 2 ∧ pathGraph.Adj 2 4 := by
    norm_num [pathGraph, pointIntervalGraph_adj_iff, pathPoint, pathLeft, pathRight, mem_Icc]
  have hnot : ¬ pathGraph.Adj 0 1 ∧ ¬ pathGraph.Adj 3 4 := by
    norm_num [pathGraph, pointIntervalGraph_adj_iff, pathPoint, pathLeft, pathRight, mem_Icc]
  have hover := pointIntervalGraph_adj_or_adj_or_adj_of_two_step mem_pathInterval hproper
    (v₁ := 0) (v₂ := 1) (v₃ := 2) (v₄ := 3) (v₅ := 4)
    (by norm_num [pathPoint]) (by norm_num [pathPoint]) (by norm_num [pathPoint])
    (by norm_num [pathPoint]) hadj.1 hadj.2
  exact (hover.resolve_left hnot.1).resolve_right hnot.2

-- The two intermediate vertices in the six-point condition can coincide.
private theorem overlappingTwoStepsClient :
    centeredGraph.Adj 0 1 ∨ centeredGraph.Adj 1 3 ∨ centeredGraph.Adj 3 4 :=
  pointIntervalGraph_adj_or_adj_or_adj_of_overlapping_two_steps
    mem_centeredInterval centeredIntervals_antichain
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3)
    (by norm_num : (1 : ℝ) < 2) (by norm_num : (2 : ℝ) < 3) (by norm_num : (3 : ℝ) < 4)
    centeredGraph_endpoint (centeredGraph_adj (by norm_num) (by norm_num))
    (centeredGraph_adj (by norm_num) (by norm_num)) (centeredGraph_adj (by norm_num) (by norm_num))

-- The middle interval [1, 1] is strictly contained in the other two intervals [0, 2].
private def nestedLeft (v : Fin 3) : ℝ := if v = 1 then 1 else 0

private def nestedRight (v : Fin 3) : ℝ := if v = 1 then 1 else 2

private def nestedPoint (v : Fin 3) : ℝ := v.val

private theorem mem_nestedInterval (v : Fin 3) :
    nestedPoint v ∈ Icc (nestedLeft v) (nestedRight v) := by
  fin_cases v <;> norm_num [nestedPoint, nestedLeft, nestedRight, mem_Icc]

private theorem nestedIntervals_not_antichain :
    ¬ IsAntichain (· ⊆ ·) (range fun v ↦ Icc (nestedLeft v) (nestedRight v)) := by
  intro h
  refine h.not_lt (mem_range_self (1 : Fin 3)) (mem_range_self (0 : Fin 3)) ?_
  apply Icc_ssubset_Icc_left <;> norm_num [nestedLeft, nestedRight]

private def nestedGraph : SimpleGraph (Fin 3) :=
  pointIntervalGraph nestedLeft nestedRight nestedPoint

private theorem nestedGraph_spanningEdge :
    nestedPoint 0 < nestedPoint 1 ∧ nestedPoint 1 < nestedPoint 2 ∧
      nestedGraph.Adj 0 2 ∧ ¬ (nestedGraph.Adj 0 1 ∨ nestedGraph.Adj 1 2) := by
  simp only [nestedGraph, pointIntervalGraph_adj_iff, mem_Icc]
  norm_num [nestedLeft, nestedRight, nestedPoint]

-- Equal degenerate intervals are allowed, and equal point values do not identify vertices.
private theorem equalSingletonIntervals :
    IsAntichain (· ⊆ ·) (range fun _ : Bool ↦ Icc (0 : ℝ) 0) ∧
      (pointIntervalGraph (fun _ : Bool ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)).Adj false true := by
  constructor
  · rw [range_const]
    exact IsAntichain.singleton
  · simp [pointIntervalGraph_adj_iff]
