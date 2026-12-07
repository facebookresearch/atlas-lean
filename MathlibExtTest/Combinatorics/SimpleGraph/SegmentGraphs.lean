/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.SimpleGraph.SegmentGraphs

namespace SimpleGraph

private def touchingSegments : Bool → Set (ℝ × ℝ)
  | false => segment ℝ (0, 0) (1, 0)
  | true => segment ℝ (1, 0) (1, 1)

-- A shared endpoint gives an edge between distinct vertices.
private theorem touchingSegments_adj : (intersectionGraph touchingSegments).Adj false true :=
  intersectionGraph_adj.mpr
    ⟨Bool.false_ne_true, ⟨(1, 0), right_mem_segment ℝ _ _, left_mem_segment ℝ _ _⟩⟩

-- A nonempty segment still has no edge to itself.
private theorem touchingSegments_irrefl : ¬(intersectionGraph touchingSegments).Adj false false := by
  simp

-- Distinct vertices with disjoint sets have no edge.
private theorem disjointSets_not_adj :
    ¬(intersectionGraph (fun b : Bool => ({b} : Set Bool))).Adj false true := by
  simp

-- Distinct indices can represent the same nonempty set. The index universe can differ.
private theorem equalSets_adj_of_distinct_indices :
    (intersectionGraph (fun _ : ULift.{1} Bool => ({true} : Set Bool))).Adj
      (ULift.up false) (ULift.up true) :=
  intersectionGraph_adj.mpr ⟨fun h => Bool.false_ne_true (congrArg ULift.down h),
    ⟨true, by simp⟩⟩

-- The result gives triangle-free segment graphs that require more than two colors.
private theorem exists_chromaticNumber_gt_two :
    ∃ S : Finset (Set (ℝ × ℝ)),
      (∀ s ∈ S, ∃ a b : ℝ × ℝ, a ≠ b ∧ s = segment ℝ a b) ∧
      (intersectionGraph (fun s : S => s.val)).CliqueFree 3 ∧
      2 < (intersectionGraph (fun s : S => s.val)).chromaticNumber := by
  obtain ⟨S, hsegments, hclique, hcolor⟩ :=
    exists_cliqueFree_intersectionGraph_not_colorable 2 (by decide)
  exact ⟨S, hsegments, hclique, lt_of_not_ge (fun h => hcolor
    (chromaticNumber_le_iff_colorable.mp h))⟩

end SimpleGraph
