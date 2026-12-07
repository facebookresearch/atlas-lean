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
* `insert 0 {1, 2}` is a child of `{1, 2}`, but `insert 1 {0, 2}`, the same set, is no child of
  `{0, 2}`, as `1` has the largest weighted degree; three applications of the parent map take
  `{0, 1, 2}` to the root `∅`;
* density does not decrease from `{0, 1, 2}` to its parent `{1, 2}` (`2 / 3 ≤ 1`), nor from
  `{0, 2}` to its parent, a single node (`0 ≤ 1`);
* the candidate test of `{0}` from `∅` takes `2` operations and that of `{0, 1, 2}` from `{1, 2}`
  takes `23`; the latter passes with threshold `2 / 3` and fails with threshold `1`;
* the traversal from `∅` with threshold `1` outputs the edges and the nodes but not `{0, 2}` or
  `{0, 1, 2}`, and with threshold `2 / 3` it outputs `{0, 1, 2}` too; with threshold `1`, the
  steps up to and including an output take at most `480` operations.
-/

namespace Cslib.Bioinformatics.InteractionNetworks.DenseModuleEnumeration

open Cslib.Algorithms.Lean (TimeM)

/-- The path `0 — 1 — 2`, with unit weights on its edges. -/
noncomputable def densePathWeights : Fin 3 → Fin 3 → ℝ := fun i j =>
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

theorem densePathWeights_symm (i j : Fin 3) : densePathWeights i j = densePathWeights j i := by
  fin_cases i <;> fin_cases j <;> simp [densePathWeights]

theorem densePathWeights_mem (i j : Fin 3) : densePathWeights i j ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> fin_cases j <;> simp [densePathWeights]

/-- The theorem, on the path. -/
local notation "pathSpec" =>
  reverse_search_tree_monotone_density densePathWeights densePathWeights_symm densePathWeights_mem

/-! ### Weighted degrees and densities -/

example : density densePathWeights ∅ = 0 := by simp [density]

example (v : Fin 3) : density densePathWeights {v} = 1 := by simp [density]

theorem weightedDegree_path_zero : weightedDegree densePathWeights {0, 1, 2} 0 = 1 := by
  simp [weightedDegree, densePathWeights]

theorem weightedDegree_path_one : weightedDegree densePathWeights {0, 1, 2} 1 = 2 := by
  norm_num [weightedDegree, densePathWeights]

theorem weightedDegree_path_two : weightedDegree densePathWeights {0, 1, 2} 2 = 1 := by
  simp [weightedDegree, densePathWeights]

theorem density_path_edge : density densePathWeights {0, 1} = 1 := by
  simp [density, densePathWeights, Finset.sum_filter]

theorem density_path_edge' : density densePathWeights {1, 2} = 1 := by
  simp [density, densePathWeights, Finset.sum_filter]

theorem density_path_nonedge : density densePathWeights {0, 2} = 0 := by
  simp [density, densePathWeights, Finset.sum_filter]

theorem density_path_all : density densePathWeights {0, 1, 2} = 2 / 3 := by
  norm_num [density, densePathWeights, Finset.sum_filter]

/-! ### The lemma, the parent map and the children -/

/-- Deleting `0`, of minimum weighted degree, from `{0, 1, 2}` raises the density to `1`. -/
example :
    density densePathWeights {0, 1, 2} ≤
      density densePathWeights (({0, 1, 2} : Finset (Fin 3)).erase 0) := by
  refine (pathSpec).1 {0, 1, 2} 0 (by simp) (by decide) fun u hu => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl | rfl <;>
    simp [weightedDegree_path_zero, weightedDegree_path_one, weightedDegree_path_two]

example : density densePathWeights (({0, 1, 2} : Finset (Fin 3)).erase 0) = 1 := by
  rw [show ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} by decide]
  simp [density, densePathWeights, Finset.sum_filter]

/-- `{1, 2}` is the parent of `{0, 1, 2}`: the nodes `0` and `2` tie for the minimum weighted
degree, and `0` comes first. -/
theorem parent_path_all : parent densePathWeights {0, 1, 2} = {1, 2} := by
  refine ((pathSpec).2.2.1 {1, 2} 0 (by decide)).2 fun u hu => ?_
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu
  rcases hu with rfl | rfl
  · left
    rw [weightedDegree_path_zero, weightedDegree_path_one]
    norm_num
  · right
    exact ⟨by rw [weightedDegree_path_zero, weightedDegree_path_two], by decide⟩

/-- `{0, 1, 2}` is no child of `{0, 2}`: the added node `1` has the largest weighted degree. -/
example : parent densePathWeights (insert 1 {0, 2}) ≠ {0, 2} := by
  rw [Ne, (pathSpec).2.2.1 {0, 2} 1 (by decide)]
  intro h
  have h0 := h 0 (by simp)
  rw [show (insert 1 {0, 2} : Finset (Fin 3)) = {0, 1, 2} by decide, weightedDegree_path_zero,
    weightedDegree_path_one] at h0
  norm_num at h0

/-- Three applications of the parent map take `{0, 1, 2}` to the root `∅`. -/
example : (parent densePathWeights)^[3] {0, 1, 2} = ∅ :=
  (pathSpec).2.2.2.1 {0, 1, 2}

/-- Density does not decrease from `{0, 1, 2}` to its parent `{1, 2}`: `2 / 3 ≤ 1`. -/
example : density densePathWeights {0, 1, 2} ≤
    density densePathWeights (parent densePathWeights {0, 1, 2}) :=
  (pathSpec).2.2.2.2.1 {0, 1, 2} (by decide)

example : density densePathWeights {0, 1, 2} = 2 / 3 ∧
    density densePathWeights (parent densePathWeights {0, 1, 2}) = 1 := by
  rw [parent_path_all, density_path_all, density_path_edge']
  exact ⟨rfl, rfl⟩

/-- Density does not decrease from `{0, 2}`, of density `0`, to its parent, a single node of
density `1`: the step from two nodes to one. -/
example :
    density densePathWeights {0, 2} ≤ density densePathWeights (parent densePathWeights {0, 2}) :=
  (pathSpec).2.2.2.2.1 {0, 2} (by decide)

example : (parent densePathWeights {0, 2}).card = 1 := by
  obtain ⟨u, hu, h, -⟩ := (pathSpec).2.1 {0, 2} (by decide)
  rw [h, Finset.card_erase_of_mem hu]
  rfl

/-! ### The candidate test -/

/-- Testing `{0}` from `∅` takes `2` operations: `1` to compare `0` with the one node of `{0}` in
the pair sum, and `1` to compare the threshold with the density. -/
example : (candidateTest densePathWeights 1 ∅ 0).time = 2 := by
  simp [candidateTest, show ({x ∈ {0} | 0 < x} : Finset (Fin 3)) = ∅ by decide]

/-- Testing `{0, 1, 2}` from `{1, 2}` takes `23` operations: `2` weight reads for the weighted
degree of `0`; `2 + 2` for each of `1` and `2` (two weight reads, two comparisons); `3` comparisons
for each of the three nodes in the pair sum and its `2 + 1 + 0` weight reads; and `1`. -/
example : (candidateTest densePathWeights 1 {1, 2} 0).time = 23 := by
  have h12 : ({1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [1, 2] := by
    rw [Finset.sort_insert, Finset.sort_singleton] <;> decide
  have h02 : ({0, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 2] := by
    rw [Finset.sort_insert, Finset.sort_singleton] <;> decide
  have h01 : ({0, 1} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1] := by
    rw [Finset.sort_insert, Finset.sort_singleton] <;> decide
  have h012 : ({0, 1, 2} : Finset (Fin 3)).sort (· ≤ ·) = [0, 1, 2] := by
    rw [Finset.sort_insert, Finset.sort_insert, Finset.sort_singleton] <;> decide
  have e0 : ({0, 1, 2} : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have e1 : ({0, 1, 2} : Finset (Fin 3)).erase 1 = {0, 2} := by decide
  have e2 : ({0, 1, 2} : Finset (Fin 3)).erase 2 = {0, 1} := by decide
  have f0 : ({x ∈ {0, 1, 2} | (0 : Fin 3) < x} : Finset (Fin 3)) = {1, 2} := by decide
  have f1 : ({x ∈ {0, 1, 2} | (1 : Fin 3) < x} : Finset (Fin 3)) = {2} := by decide
  have f2 : ({x ∈ {0, 1, 2} | (2 : Fin 3) < x} : Finset (Fin 3)) = ∅ := by decide
  simp [candidateTest, h12, h02, h01, h012, e0, e1, e2, f0, f1, f2]

/-- With threshold `2 / 3`, the test of `{0, 1, 2}` from `{1, 2}` passes. -/
example : (candidateTest densePathWeights (2 / 3) {1, 2} 0).ret = true := by
  rw [((pathSpec).2.2.2.2.2 (2 / 3) (by norm_num)).1 {1, 2} 0 (by decide)]
  exact ⟨parent_path_all, by rw [density_path_all]⟩

/-- With threshold `1`, the test of `{0, 1, 2}` from `{1, 2}` fails: the density is `2 / 3`. -/
example : (candidateTest densePathWeights 1 {1, 2} 0).ret = false := by
  rw [Bool.eq_false_iff, Ne, ((pathSpec).2.2.2.2.2 1 one_pos).1 {1, 2} 0 (by decide),
    density_path_all]
  norm_num

/-! ### The traversal -/

/-- With threshold `1`, the traversal from `∅` outputs the edge `{0, 1}`. -/
example :
    ({0, 1} : Finset (Fin 3)) ∈
      ((denseModuleSearch densePathWeights 1 ∅).map TimeM.ret).reduceOption := by
  rw [((pathSpec).2.2.2.2.2 1 one_pos).2.2.1, density_path_edge]

/-- With threshold `1`, the traversal from `∅` outputs the edge `{1, 2}`. -/
example :
    ({1, 2} : Finset (Fin 3)) ∈
      ((denseModuleSearch densePathWeights 1 ∅).map TimeM.ret).reduceOption := by
  rw [((pathSpec).2.2.2.2.2 1 one_pos).2.2.1, density_path_edge']

/-- With threshold `1`, the traversal from `∅` outputs each node. -/
example (v : Fin 3) :
    ({v} : Finset (Fin 3)) ∈
      ((denseModuleSearch densePathWeights 1 ∅).map TimeM.ret).reduceOption := by
  rw [((pathSpec).2.2.2.2.2 1 one_pos).2.2.1]
  simp [density]

/-- With threshold `1`, the traversal from `∅` outputs neither `{0, 2}` nor `{0, 1, 2}`. -/
example :
    ({0, 2} : Finset (Fin 3)) ∉
        ((denseModuleSearch densePathWeights 1 ∅).map TimeM.ret).reduceOption ∧
      ({0, 1, 2} : Finset (Fin 3)) ∉
        ((denseModuleSearch densePathWeights 1 ∅).map TimeM.ret).reduceOption := by
  rw [((pathSpec).2.2.2.2.2 1 one_pos).2.2.1,
    ((pathSpec).2.2.2.2.2 1 one_pos).2.2.1, density_path_nonedge, density_path_all]
  norm_num

/-- With threshold `2 / 3`, the traversal from `∅` outputs `{0, 1, 2}`. -/
example : ({0, 1, 2} : Finset (Fin 3)) ∈
    ((denseModuleSearch densePathWeights (2 / 3) ∅).map TimeM.ret).reduceOption := by
  rw [((pathSpec).2.2.2.2.2 (2 / 3) (by norm_num)).2.2.1, density_path_all]

/-- With threshold `1`, the steps of the traversal from `∅` up to and including an output take at
most `3 (3 + 1)^2 (3^2 + 1) = 480` operations. -/
example (l : List (TimeM ℕ (Option (Finset (Fin 3)))))
    (hl : l <:+: denseModuleSearch densePathWeights 1 ∅) (hnone : ∀ x ∈ l.dropLast, x.ret = none) :
    (l.map TimeM.time).sum ≤ 480 := by
  simpa using ((pathSpec).2.2.2.2.2 1 one_pos).2.2.2 l hl hnone

end Cslib.Bioinformatics.InteractionNetworks.DenseModuleEnumeration
