/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.InteractionNetworks.DenseModuleEnumeration
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Dense module enumeration tests

The path `0 — 1 — 2` with unit weights on its two edges, as a network on `Fin 3`:

* the weighted degrees in `{0, 1, 2}` are `1`, `2` and `1`;
* the densities of `∅`, of a node, of the edges `{0, 1}` and `{1, 2}`, of the non-edge `{0, 2}`
  and of `{0, 1, 2}` are `0`, `1`, `1`, `1`, `0` and `2 / 3`;
* deleting the node `0`, of minimum weighted degree, from `{0, 1, 2}` raises the density from
  `2 / 3` to `1` (the lemma), and `{1, 2}` is the parent of `{0, 1, 2}`, by the description of the
  children: the node `2` ties with `0` in weighted degree but comes later;
* `{0, 1, 2}` is not the parent of `{1, 2}` with `1` added back: `insert 0 {1, 2}` is a child of
  `{1, 2}`, but `insert 1 {0, 2}` is no child of `{0, 2}`, as `1` has the largest weighted degree;
* the traversal from `∅` with threshold `1` outputs the edges and the nodes but not `{0, 2}` or
  `{0, 1, 2}`, and with threshold `2 / 3` it outputs `{0, 1, 2}` too.
-/

namespace Cslib.Bioinformatics.InteractionNetworks.DenseModuleEnumeration

/-- The path `0 — 1 — 2`, with unit weights on its edges. -/
noncomputable def pathWeights : Fin 3 → Fin 3 → ℝ := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

theorem pathWeights_symm (i j : Fin 3) : pathWeights i j = pathWeights j i := by
  fin_cases i <;> fin_cases j <;> simp [pathWeights]

theorem pathWeights_mem (i j : Fin 3) : pathWeights i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [pathWeights]

/-! ### Weighted degrees and densities -/

example : density pathWeights ∅ = 0 := by simp [density]

example (v : Fin 3) : density pathWeights {v} = 1 := by simp [density]

theorem weightedDegree_path_zero : weightedDegree pathWeights {0, 1, 2} 0 = 1 := by
  simp [weightedDegree, pathWeights]

theorem weightedDegree_path_one : weightedDegree pathWeights {0, 1, 2} 1 = 2 := by
  norm_num [weightedDegree, pathWeights]

theorem weightedDegree_path_two : weightedDegree pathWeights {0, 1, 2} 2 = 1 := by
  simp [weightedDegree, pathWeights]

theorem density_path_edge : density pathWeights {0, 1} = 1 := by
  simp [density, pathWeights, Finset.sum_filter]

theorem density_path_nonedge : density pathWeights {0, 2} = 0 := by
  simp [density, pathWeights, Finset.sum_filter]

theorem density_path_all : density pathWeights {0, 1, 2} = 2 / 3 := by
  norm_num [density, pathWeights, Finset.sum_filter]

/-! ### The lemma, the parent map and the children -/

/-- Deleting `0`, of minimum weighted degree, from `{0, 1, 2}` raises the density to `1`. -/
example :
    density pathWeights {0, 1, 2} ≤ density pathWeights (({0, 1, 2} : Finset (Fin 3)).erase 0) := by
  refine (reverse_search_tree_monotone_density pathWeights pathWeights_symm pathWeights_mem).1
    {0, 1, 2} 0 (by simp) (by decide) fun u hu => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;>
    simp [weightedDegree_path_zero, weightedDegree_path_one, weightedDegree_path_two]

example : density pathWeights (({0, 1, 2} : Finset (Fin 3)).erase 0) = 1 := by
  rw [show ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} by decide]
  simp [density, pathWeights, Finset.sum_filter]

/-- `{1, 2}` is the parent of `{0, 1, 2}`: the nodes `0` and `2` tie for the minimum weighted
degree, and `0` comes first. -/
theorem parent_path_all : parent pathWeights {0, 1, 2} = {1, 2} := by
  refine ((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.1 {1, 2} 0 (by decide)).2 fun u hu => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · left
    rw [weightedDegree_path_zero, weightedDegree_path_one]
    norm_num
  · right
    exact ⟨by rw [weightedDegree_path_zero, weightedDegree_path_two], by decide⟩

/-- `{0, 1, 2}` is no child of `{0, 2}`: the added node `1` has the largest weighted degree. -/
example : parent pathWeights (insert 1 {0, 2}) ≠ {0, 2} := by
  rw [Ne, (reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.1 {0, 2} 1 (by decide)]
  intro h
  have h0 := h 0 (by simp)
  rw [show (insert 1 {0, 2} : Finset (Fin 3)) = {0, 1, 2} by decide, weightedDegree_path_zero,
    weightedDegree_path_one] at h0
  norm_num at h0

/-- Three applications of the parent map take `{0, 1, 2}` to the root `∅`. -/
example : (parent pathWeights)^[3] {0, 1, 2} = ∅ :=
  (reverse_search_tree_monotone_density pathWeights pathWeights_symm pathWeights_mem).2.2.2.1
    {0, 1, 2}

/-! ### The traversal -/

/-- With threshold `1`, the traversal from `∅` outputs the edge `{0, 1}`. -/
example : ({0, 1} : Finset (Fin 3)) ∈ (denseModuleSearch pathWeights 1 ∅).reduceOption := by
  rw [((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.2.2.2 1 one_pos).2.1, density_path_edge]

/-- With threshold `1`, the traversal from `∅` outputs each node. -/
example (v : Fin 3) :
    ({v} : Finset (Fin 3)) ∈ (denseModuleSearch pathWeights 1 ∅).reduceOption := by
  rw [((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.2.2.2 1 one_pos).2.1]
  simp [density]

/-- With threshold `1`, the traversal from `∅` outputs neither `{0, 2}` nor `{0, 1, 2}`. -/
example : ({0, 2} : Finset (Fin 3)) ∉ (denseModuleSearch pathWeights 1 ∅).reduceOption ∧
    ({0, 1, 2} : Finset (Fin 3)) ∉ (denseModuleSearch pathWeights 1 ∅).reduceOption := by
  rw [((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.2.2.2 1 one_pos).2.1,
    ((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.2.2.2 1 one_pos).2.1, density_path_nonedge, density_path_all]
  norm_num

/-- With threshold `2 / 3`, the traversal from `∅` outputs `{0, 1, 2}`. -/
example :
    ({0, 1, 2} : Finset (Fin 3)) ∈ (denseModuleSearch pathWeights (2 / 3) ∅).reduceOption := by
  rw [((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.2.2.2 (2 / 3) (by norm_num)).2.1, density_path_all]

/-- With threshold `1`, the traversal from `∅` rejects at most `9` candidates in a row. -/
example (l : List (Option (Finset (Fin 3)))) (hl : l <:+: denseModuleSearch pathWeights 1 ∅)
    (hnone : ∀ x ∈ l, x = none) : l.length ≤ 9 :=
  ((reverse_search_tree_monotone_density pathWeights pathWeights_symm
    pathWeights_mem).2.2.2.2.2 1 one_pos).2.2 l hl hnone

end Cslib.Bioinformatics.InteractionNetworks.DenseModuleEnumeration
