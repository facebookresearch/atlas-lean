/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.DOO
import CSLibExtTest.MachineLearning.OptimisticOptimization.HierarchicalPartitionTests
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Tests for DOO

A hand-run of DOO on the dyadic partition of `[0, 1)` with `K = 2`, for `f(x) = x` and
`δ(h) = 2^{-h}`, with budget `2`. Every run expands the root `(0, 0)`, the only leaf of `T₀`, and
then the node `(1, 1)` of the cell `[1/2, 1)`, whose b-value `f(x_{1,1}) + 1/2 ≥ 1` exceeds that of
`(1, 0)`, below `1`. The returned point is then at least `3/4`, the left end of the cell of the
node `(2, 3)` of `T₂`. Every budget has a run.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.DOOTests

open Set Cslib.MachineLearning.OptimisticOptimization
open CSLibExtTest.MachineLearning.OptimisticOptimization

/-- The function `f(x) = x` on `[0, 1)`. -/
noncomputable def f (x : Ico (0 : ℝ) 1) : ℝ := x

/-- `δ(h) = 2^{-h}`. -/
noncomputable def δ (h : ℕ) : ℝ := 1 / 2 ^ h

/-- The center of the dyadic cell `(h, i)` lies in `[i 2^{-h}, (i + 1) 2^{-h})`. -/
theorem center_mem_Ico (h : ℕ) (i : Fin (2 ^ h)) :
    (i : ℝ) / 2 ^ h ≤ dyadic.center h i ∧ (dyadic.center h i : ℝ) < (i + 1) / 2 ^ h := by
  have := dyadic.center_mem h i
  rwa [dyadic_cell, mem_preimage, mem_Ico] at this

/-- The b-value of the node `(1, 0)` is below `1`. -/
theorem bValue_child_zero_lt : dyadic.bValue f δ (Node.root.child 0) < 1 := by
  have := (center_mem_Ico 1 ⟨2 * 0 + 0, by norm_num⟩).2
  simp only [HierarchicalPartition.bValue, Node.child, Node.root, f, δ] at this ⊢
  norm_num at this ⊢
  linarith

/-- The b-value of the node `(1, 1)` is at least `1`. -/
theorem one_le_bValue_child_one : 1 ≤ dyadic.bValue f δ (Node.root.child 1) := by
  have := (center_mem_Ico 1 ⟨2 * 0 + 1, by norm_num⟩).1
  simp only [HierarchicalPartition.bValue, Node.child, Node.root, f, δ] at this ⊢
  norm_num at this ⊢
  linarith

/-- In every run, the first node expanded is the root, the only leaf of `T₀ = {(0, 0)}`. -/
theorem first_expansion {n : ℕ} {e : ℕ → Node 2} {r : Node 2}
    (h : dyadic.IsDOORun f δ n e r) (hn : 0 < n) : e 0 = Node.root :=
  (h.isLeaf hn).1

/-- A leaf of `T₁ = {(0, 0), (1, 0), (1, 1)}` is `(1, 0)` or `(1, 1)`. -/
theorem isLeaf_one {e : ℕ → Node 2} (he : e 0 = Node.root) {m : Node 2}
    (hm : IsLeaf (expansionTrees e 1) m) : ∃ k, m = Node.root.child k := by
  rw [expansionTrees_succ, he] at hm
  rcases hm.1 with hm' | ⟨k, rfl⟩
  · rw [expansionTrees_zero, mem_singleton_iff] at hm'
    subst hm'
    exact absurd (child_mem_expand _ _ 0) (hm.2 0)
  · exact ⟨k, rfl⟩

/-- In every run with budget `2`, the second node expanded is `(1, 1)`, of the cell `[1/2, 1)`. -/
theorem second_expansion {e : ℕ → Node 2} {r : Node 2} (h : dyadic.IsDOORun f δ 2 e r) :
    e 1 = Node.root.child 1 := by
  have he := first_expansion h (by norm_num)
  have hleaf : IsLeaf (expansionTrees e 1) (Node.root.child 1) := by
    refine ⟨?_, fun k hk ↦ ?_⟩
    · rw [expansionTrees_succ, he]
      exact child_mem_expand _ _ 1
    · rw [expansionTrees_succ, he] at hk
      rcases hk with hk | ⟨k', hk'⟩
      · exact Node.child_ne_root _ _ (mem_singleton_iff.1 hk)
      · have := congrArg Sigma.fst hk'
        simp [Node.root] at this
  have hle := h.bValue_le (by norm_num) hleaf
  obtain ⟨k, hk⟩ := isLeaf_one he (h.isLeaf (by norm_num : 1 < 2))
  rw [hk] at hle ⊢
  fin_cases k
  · exact absurd (bValue_child_zero_lt.trans_le (one_le_bValue_child_one.trans hle)) (lt_irrefl _)
  · rfl

/-- So the returned point `x(2)` of every run with budget `2` is at least `3/4`. -/
example {e : ℕ → Node 2} {r : Node 2} (h : dyadic.IsDOORun f δ 2 e r) :
    3 / 4 ≤ f (dyadic.center r.1 r.2) := by
  have hmem : (Node.root.child 1).child 1 ∈ expansionTrees e 2 := by
    rw [expansionTrees_succ, second_expansion h]
    exact child_mem_expand _ _ 1
  have hlow := (center_mem_Ico ((Node.root.child 1).child 1).1 ((Node.root.child 1).child 1).2).1
  have hval : ((((Node.root.child 1).child 1 : Node 2).2 : ℕ) : ℝ) /
      2 ^ ((Node.root.child 1).child 1 : Node 2).1 = 3 / 4 := by
    simp only [Node.child, Node.root, Fin.val_one]
    norm_num
  have hle := h.2.2 _ hmem
  simp only [f] at hle ⊢
  linarith

/-- Every budget has a run of DOO. -/
example (n : ℕ) : ∃ e r, dyadic.IsDOORun f δ n e r :=
  HierarchicalPartition.exists_isDOORun dyadic f δ n

end CSLibExtTest.MachineLearning.OptimisticOptimization.DOOTests
