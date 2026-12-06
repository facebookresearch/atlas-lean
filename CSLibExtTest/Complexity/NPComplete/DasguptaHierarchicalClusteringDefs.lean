/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.NPComplete.DasguptaHierarchicalClusteringDefs

namespace MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering

open MetaMathlibExt.BitstringEncoding (bitDecode bitDecode_bitEncode bitEncode)
open Cslib.Bioinformatics.Clustering.OptimalLeafOrdering

/-- On a decoded instance the decision problem is well-formedness and feasibility. -/
example (i : DasguptaHierarchicalClusteringInstance) :
    dasguptaHierarchicalClusteringDec (bitEncode i) = true ↔
      WellFormed i ∧ DasguptaHierarchicalClusteringFeasible i := by
  simp [dasguptaHierarchicalClusteringDec, bitDecode_bitEncode]

/-- The tree `((0, 1), 2)`. -/
private abbrev t3 : Dendrogram ℕ := .node (.node (.leaf 0) (.leaf 1)) (.leaf 2)

/-- `lcaLeafCount` counts the leaves below the lowest common ancestor: `2` for the siblings
`0, 1` and `3` for `0, 2`; a leaf on its own counts `1`. -/
example : lcaLeafCount t3 0 1 = 2 ∧ lcaLeafCount t3 0 2 = 3 ∧ lcaLeafCount (.leaf 5) 5 5 = 1 := by
  decide

/-- `cost` weighs each edge by that count: weights `1` on `0 - 1` and `2` on `0 - 2` give
`1 * 2 + 2 * 3`. -/
example : cost (3, [(0, 1, 1), (0, 2, 2)], 0) t3 = 8 := by decide

/-- One edge of weight `1` on two points, with cost bound `K`. -/
private abbrev pair (K : ℕ) : DasguptaHierarchicalClusteringInstance := (2, [(0, 1, 1)], K)

/-- Joining the two leaves costs `1 * 2`. -/
private theorem pair2_feasible : DasguptaHierarchicalClusteringFeasible (pair 2) :=
  ⟨.node (.leaf 0) (.leaf 1), by decide, by decide⟩

/-- The decision problem accepts the pair with bound `2`. -/
example : dasguptaHierarchicalClusteringDec (bitEncode (pair 2)) = true := by
  have hw : WellFormed (pair 2) := by unfold WellFormed; decide
  simp [dasguptaHierarchicalClusteringDec, bitDecode_bitEncode, hw, pair2_feasible]

/-- Every dendrogram has a leaf. -/
private theorem leaves_length_pos : ∀ T : Dendrogram ℕ, 0 < T.leaves.length
  | .leaf _ => by simp [Dendrogram.leaves]
  | .node l r => by
    have := leaves_length_pos l
    simp only [Dendrogram.leaves, List.length_append]
    omega

/-- Two different leaves have a common ancestor with at least two leaves below it. -/
private theorem two_le_lca : ∀ (T : Dendrogram ℕ) (i j : ℕ), i ≠ j → i ∈ T.leaves →
    j ∈ T.leaves → 2 ≤ lcaLeafCount T i j
  | .leaf a, i, j, hij, hi, hj => by
    simp only [Dendrogram.leaves, List.mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hij
  | .node l r, i, j, hij, hi, hj => by
    unfold lcaLeafCount
    split_ifs with h₁ h₂
    · exact two_le_lca l i j hij h₁.1 h₁.2
    · exact two_le_lca r i j hij h₂.1 h₂.2
    · have := leaves_length_pos l
      have := leaves_length_pos r
      simp only [Dendrogram.leaves, List.length_append]
      omega

/-- The two leaves always meet in a cluster of two, so the cost is at least `2`. -/
private theorem pair1_infeasible : ¬ DasguptaHierarchicalClusteringFeasible (pair 1) := by
  rintro ⟨T, hT, hc⟩
  have h2 := two_le_lca T 0 1 (by decide) (hT.mem_iff.mpr (by simp)) (hT.mem_iff.mpr (by simp))
  simp only [cost, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, one_mul,
    add_zero] at hc
  change _ ≤ 1 at hc
  omega

/-- The decision problem rejects the well-formed pair with bound `1`. -/
example : WellFormed (pair 1) ∧
    dasguptaHierarchicalClusteringDec (bitEncode (pair 1)) = false := by
  refine ⟨by unfold WellFormed; decide, ?_⟩
  simp [dasguptaHierarchicalClusteringDec, bitDecode_bitEncode, pair1_infeasible]

/-- An edge of weight `0` costs nothing, so it is feasible with bound `0`, but malformed. -/
example : DasguptaHierarchicalClusteringFeasible ((2, [(0, 1, 0)], 0) :
      DasguptaHierarchicalClusteringInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 0)], 0) : DasguptaHierarchicalClusteringInstance) :=
  ⟨⟨.node (.leaf 0) (.leaf 1), by decide, by decide⟩, by unfold WellFormed; decide⟩

/-- Malformed: no points, and an edge listed in both directions. -/
example : ¬ WellFormed ((0, [], 5) : DasguptaHierarchicalClusteringInstance) ∧
    ¬ WellFormed ((2, [(0, 1, 1), (1, 0, 1)], 5) : DasguptaHierarchicalClusteringInstance) := by
  constructor <;> (unfold WellFormed; decide)

/-- A lone continuation bit decodes to no instance and is rejected. -/
example : dasguptaHierarchicalClusteringDec [true] = false := by
  have h : bitDecode (α := DasguptaHierarchicalClusteringInstance) [true] = none := rfl
  simp [dasguptaHierarchicalClusteringDec, h]

end MetaMathlibExt.Complexity.NPComplete.DasguptaHierarchicalClustering
