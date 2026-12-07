/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.TreeOfCoverings
import CSLibExtTest.MachineLearning.OptimisticOptimization.HierarchicalPartitionTests
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Tree of coverings tests

The dyadic tree of coverings of `[0, 1)`, whose region `(h, i)` is `[i 2^{-h}, (i + 1) 2^{-h})`: its
children, a descendant and a node that is not one, and the covering of `[0, 1)` by the regions of
each depth. The descendants of a child are descendants of its parent, and every node is a descendant
of the root. A tree of coverings with empty regions and one whose regions overlap. The dyadic
hierarchical partition of `[0, 1)` with `K = 2`, from the tests of hierarchical partitions, whose
cells are measurable, and the tree of coverings it gives, which is the dyadic tree.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization

open Set Cslib.MachineLearning.OptimisticOptimization

/-! ## The dyadic tree of coverings of `[0, 1)` -/

/-- The dyadic tree of coverings of `[0, 1)`: the region `(h, i)` is the interval
`[i 2^{-h}, (i + 1) 2^{-h})`. -/
noncomputable def dyadicTree : TreeOfCoverings (Ico (0 : ℝ) 1) where
  region h i := Subtype.val ⁻¹' Ico ((i : ℝ) / 2 ^ h) ((i + 1) / 2 ^ h)
  measurableSet_region _ _ := measurable_subtype_coe measurableSet_Ico
  region_zero i := by
    ext x
    simp
  union_children h i := by
    rw [← preimage_union]
    congr 1
    push_cast
    have e₁ : 2 * (i : ℝ) / 2 ^ (h + 1) = i / 2 ^ h := by rw [pow_succ]; field_simp
    have e₂ : (2 * (i : ℝ) + 1 + 1) / 2 ^ (h + 1) = (i + 1) / 2 ^ h := by
      rw [pow_succ]; field_simp; ring
    have e₃ : (2 * (i : ℝ) + 1) / 2 ^ (h + 1) = (i + 1 / 2) / 2 ^ h := by
      rw [pow_succ]; field_simp
    rw [e₁, e₂, e₃]
    exact Ico_union_Ico_eq_Ico (by gcongr; linarith) (by gcongr; linarith)

theorem mem_dyadicTree_region {h : ℕ} {i : Fin (2 ^ h)} {x : Ico (0 : ℝ) 1} :
    x ∈ dyadicTree.region h i ↔ (i : ℝ) ≤ 2 ^ h * x ∧ 2 ^ h * (x : ℝ) < i + 1 := by
  simp only [dyadicTree, mem_preimage, mem_Ico]
  rw [div_le_iff₀ (by positivity), lt_div_iff₀ (by positivity), mul_comm (x : ℝ)]

/-- The children of the root are `[0, 1/2)` and `[1/2, 1)`. -/
example : dyadicTree.region 1 0 = Subtype.val ⁻¹' Ico 0 (1 / 2) ∧
    dyadicTree.region 1 1 = Subtype.val ⁻¹' Ico (1 / 2) 1 := by
  refine ⟨?_, ?_⟩ <;> simp [dyadicTree]

/-- The node `(3, 5)` is a descendant of the node `(1, 1)`: it is the second child of `(2, 2)`, the
first child of `(1, 1)`. -/
theorem isDescendant_three_five : TreeOfCoverings.IsDescendant 1 1 3 5 :=
  .right (.left .refl)

/-- So the region `[5/8, 3/4)` of `(3, 5)` is contained in the region `[1/2, 1)` of `(1, 1)`. -/
example : dyadicTree.region 3 5 ⊆ dyadicTree.region 1 1 :=
  dyadicTree.region_subset_of_isDescendant isDescendant_three_five

/-- A descendant of the first child `(2, 2)` of `(1, 1)` is a descendant of `(1, 1)`, by the
characterization of the descendants of a node as the node and the descendants of its children. -/
example (g : ℕ) (j : Fin (2 ^ g)) (hd : TreeOfCoverings.IsDescendant 2 2 g j) :
    TreeOfCoverings.IsDescendant 1 1 g j :=
  TreeOfCoverings.isDescendant_iff.2 (Or.inr (Or.inl hd))

/-- Every node `(g, j)` is a descendant of the root `(0, 0)`, by induction on `g`, as `(g + 1, j)`
is a child of `(g, j / 2)`. -/
theorem isDescendant_root (g : ℕ) (j : Fin (2 ^ g)) : TreeOfCoverings.IsDescendant 0 0 g j := by
  induction g with
  | zero =>
    obtain rfl : j = 0 := Fin.ext (by have := j.2; simp at this; omega)
    exact .refl
  | succ g ih =>
    have hj : (j : ℕ) / 2 < 2 ^ g := Nat.div_lt_of_lt_mul (Nat.pow_succ' (m := 2) ▸ j.2)
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have e : j = ⟨2 * (j / 2), TreeOfCoverings.two_mul_lt ⟨j / 2, hj⟩⟩ :=
        Fin.ext (show (j : ℕ) = 2 * (j / 2) by omega)
      rw [e]
      exact (ih ⟨j / 2, hj⟩).left
    · have e : j = ⟨2 * (j / 2) + 1, TreeOfCoverings.two_mul_add_one_lt ⟨j / 2, hj⟩⟩ :=
        Fin.ext (show (j : ℕ) = 2 * (j / 2) + 1 by omega)
      rw [e]
      exact (ih ⟨j / 2, hj⟩).right

/-- The node `(2, 0)` is not a descendant of the node `(1, 1)`: the point `0` lies in the region
`[0, 1/4)` of `(2, 0)` but not in the region `[1/2, 1)` of `(1, 1)`. -/
example : ¬ TreeOfCoverings.IsDescendant 1 1 2 0 := by
  intro hd
  have h0 := dyadicTree.region_subset_of_isDescendant hd
    (show (⟨0, le_rfl, one_pos⟩ : Ico (0 : ℝ) 1) ∈ dyadicTree.region 2 0 by simp [dyadicTree])
  norm_num [dyadicTree] at h0

/-- The region of `(3, 5)` is `[5/8, 3/4)`. -/
example : dyadicTree.region 3 5 = Subtype.val ⁻¹' Ico (5 / 8) (3 / 4) := by
  simp [dyadicTree]
  norm_num

/-- The regions of each depth cover `[0, 1)`. -/
example (h : ℕ) : ⋃ i, dyadicTree.region h i = univ := dyadicTree.iUnion_region h

/-- The point `3/10` lies in the region `[1/4, 1/2)` of depth `2`. -/
example : (⟨3 / 10, by norm_num, by norm_num⟩ : Ico (0 : ℝ) 1) ∈ dyadicTree.region 2 1 := by
  rw [mem_dyadicTree_region]
  norm_num

/-- The regions of the same depth of the dyadic tree are pairwise disjoint. -/
theorem dyadicTree_disjoint {h : ℕ} {i j : Fin (2 ^ h)} (hij : i ≠ j) :
    Disjoint (dyadicTree.region h i) (dyadicTree.region h j) := by
  refine disjoint_left.2 fun x hx hx' ↦ hij (Fin.ext ?_)
  rw [mem_dyadicTree_region] at hx hx'
  have h₁ : (i : ℝ) < j + 1 := by linarith [hx.1, hx'.2]
  have h₂ : (j : ℝ) < i + 1 := by linarith [hx'.1, hx.2]
  have : (i : ℕ) < j + 1 := by exact_mod_cast h₁
  have : (j : ℕ) < i + 1 := by exact_mod_cast h₂
  omega

/-! ## Empty and overlapping regions -/

/-- A tree of coverings with empty regions: the region of `(h, 0)` is the whole space and every
other region is empty. -/
def leftTree (X : Type*) [MeasurableSpace X] : TreeOfCoverings X where
  region _ i := if (i : ℕ) = 0 then univ else ∅
  measurableSet_region _ _ := by split_ifs <;> simp
  region_zero i := by simp
  union_children _ i := by
    by_cases hi : (i : ℕ) = 0 <;> simp [hi]

/-- The region of the node `(1, 1)` of `leftTree` is empty. -/
example (X : Type*) [MeasurableSpace X] : (leftTree X).region 1 1 = ∅ := by
  simp [leftTree]

/-- The regions of each depth of `leftTree` still cover the space. -/
example (X : Type*) [MeasurableSpace X] (h : ℕ) : ⋃ i, (leftTree X).region h i = univ :=
  (leftTree X).iUnion_region h

/-- A tree of coverings whose regions are all the whole space. -/
def univTree (X : Type*) [MeasurableSpace X] : TreeOfCoverings X where
  region _ _ := univ
  measurableSet_region _ _ := MeasurableSet.univ
  region_zero _ := rfl
  union_children _ _ := union_self _

/-- The regions of the two children of the root of `univTree ℕ` are not disjoint. -/
example : ¬ Disjoint ((univTree ℕ).region 1 0) ((univTree ℕ).region 1 1) := by
  simp [univTree]

/-! ## The dyadic hierarchical partition of `[0, 1)` -/

/-- The cells of the dyadic hierarchical partition `dyadic` of `[0, 1)` with `K = 2`, from the tests
of hierarchical partitions, are the regions of the dyadic tree. -/
theorem dyadic_cell_eq_region : dyadic.cell = dyadicTree.region := by
  funext h i
  rw [dyadic_cell]
  rfl

theorem measurableSet_dyadic_cell (h : ℕ) (i : Fin (2 ^ h)) : MeasurableSet (dyadic.cell h i) :=
  dyadic_cell_eq_region ▸ dyadicTree.measurableSet_region h i

/-- The cells of the dyadic hierarchical partition are the regions of a tree of coverings. -/
example : ∃ T : TreeOfCoverings (Ico (0 : ℝ) 1), T.region = dyadic.cell :=
  dyadic.exists_treeOfCoverings measurableSet_dyadic_cell

/-- The tree of coverings given by the dyadic hierarchical partition is the dyadic tree: the
children `(h + 1, 2 * i + k)`, `k : Fin 2`, of the partition are those of the tree. -/
example : dyadic.toTreeOfCoverings measurableSet_dyadic_cell = dyadicTree :=
  TreeOfCoverings.ext dyadic_cell_eq_region

open Function in
/-- Its regions of each depth are pairwise disjoint, as the cells of a hierarchical partition. -/
example (h : ℕ) :
    Pairwise (Disjoint on (dyadic.toTreeOfCoverings measurableSet_dyadic_cell).region h) :=
  dyadic.pairwise_disjoint_cell h

/-- The region `(2, 1)` of this tree, which the source writes `P_{2,2}`, is the cell
`(2, 1) = [1/4, 1/2)` of the partition. -/
example : (dyadic.toTreeOfCoverings measurableSet_dyadic_cell).region 2 1 =
    Subtype.val ⁻¹' Ico (1 / 4) (1 / 2) := by
  rw [HierarchicalPartition.toTreeOfCoverings_region, dyadic_cell]
  norm_num

end CSLibExtTest.MachineLearning.OptimisticOptimization
