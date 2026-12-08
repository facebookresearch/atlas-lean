/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.OptimisticOptimization.SOODepth

/-!
# Tests for the depth reached by SOO along an optimal branch

The partition of the one-point type with branching factor `K = 1`, all of whose cells are the
whole space, with the zero semi-metric, the diameter bound `δ = 1` and a constant objective: every
cell contains the maximizer, and every set `I_l` has one element. A run of SOO with the constant
depth function `1` and budget `2` expands the root, then the node `(1, 0)`. With `t = 2` and
`h = 1`, the hypothesis `t ≥ H (|I_0| + |I_1|) = 2` holds, and the theorem gives a node of depth at
least `1` among the first two expansions, here `(1, 0)`. With `t = 1` the hypothesis fails, and
indeed the first expansion, the root, has depth `0`. With `h = 0` the conclusion always holds, by
the root.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests

open Set Finset Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.HierarchicalPartition

/-- The partition of the one-point type with `K = 1`: every cell is the whole space. -/
def P : HierarchicalPartition Unit 1 where
  cell _ _ := Set.univ
  center _ _ := ()
  center_mem _ _ := Set.mem_univ _
  cell_zero _ := rfl
  pairwise_disjoint_children _ _ k k' hkk' := absurd (Subsingleton.elim k k') hkk'
  iUnion_children _ _ := iUnion_const _

/-- The zero semi-metric on the one-point type. -/
def ℓ : SemiMetric Unit where
  toFun _ _ := 0
  nonneg' _ _ := le_rfl
  symm' _ _ := rfl
  eq_zero_iff' _ _ := ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ rfl⟩

/-- The constant diameter bound `δ = 1`. -/
def δ : ℕ → ℝ := fun _ ↦ 1

/-- The constant objective `0`. -/
def f : Unit → ℝ := fun _ ↦ 0

theorem boundsDiameters : P.BoundsDiameters ℓ δ :=
  ⟨fun _ ↦ one_pos, fun _ ↦ le_rfl, fun _ _ _ _ ↦ by simp [ℓ, δ, DFunLike.coe]⟩

theorem smooth : ∀ x, f x ≤ f () ∧ f () - f x ≤ ℓ x () :=
  fun _ ↦ ⟨le_rfl, by simp [f, ℓ, DFunLike.coe]⟩

/-- Every set `I_l` has one element. -/
theorem card_I (l : ℕ) :
    (univ.filter fun i : Fin (1 ^ l) ↦ f () ≤ f (P.center l i) + δ l).card = 1 := by
  simp [f, δ]

/-- The nodes that the run expands: the root, then `(1, 0)`. -/
def e : ℕ → Node 1
  | 0 => Node.root
  | _ => Node.root.child 0

theorem e_zero : e 0 = Node.root := rfl

theorem e_one : e 1 = Node.root.child 0 := rfl

theorem isLeaf_one : IsLeaf (expansionTrees e 1) (Node.root.child 0) :=
  (isLeaf_expansionTrees_iff one_pos).2
    ⟨child_mem_expand _ _ 0, fun s hs he ↦ by
      rw [Nat.lt_one_iff.1 hs, e_zero] at he
      exact Node.child_ne_root _ _ he.symm⟩

theorem not_isLeaf_root : ¬ IsLeaf (expansionTrees e 1) Node.root := fun h ↦
  ((isLeaf_expansionTrees_iff one_pos).1 h).2 0 one_pos e_zero

/-- The run of SOO with the constant depth function `1` and budget `2`. -/
theorem runFrom : P.SOORunFrom f (fun _ ↦ 1) 2 e 0 := by
  -- Sweep 1 has the range of depths `0` and expands the root.
  have hd0 : min (depth (expansionTrees e 0)) 1 = 0 := by
    rw [expansionTrees_zero, depth, Set.image_singleton, csSup_singleton]
    rfl
  refine .sweep (j := 1) (by norm_num) ?_ ?_
  · rw [hd0]
    exact .expand (by norm_num) le_rfl isLeaf_singleton_root rfl (fun _ _ _ ↦ le_rfl) bot_le
      (.done (by norm_num) (by norm_num))
  -- Sweep 2 has the range of depths `0, 1`: no leaf at depth `0`, then it expands `(1, 0)`, the
  -- second expansion, and the run stops.
  have hfin : (expansionTrees e 1).Finite :=
    IsExplorationTree.finite ⟨1, isExplorationTreeAfter_expansionTrees fun s hs ↦ by
      rw [Nat.lt_one_iff.1 hs, e_zero]; exact isLeaf_singleton_root⟩
  have hd1 : min (depth (expansionTrees e 1)) 1 = 1 :=
    min_eq_right (le_depth hfin (child_mem_expand _ _ (0 : Fin 1)))
  refine .sweep (j := 2) (by norm_num) ?_ .finish
  rw [hd1]
  refine .skip (by norm_num) (by norm_num) (fun m hm h0 ↦ ?_) ?_
  · rw [Node.eq_root_of_fst_eq_zero h0] at hm
    exact absurd hm not_isLeaf_root
  exact .expand (by norm_num) le_rfl isLeaf_one rfl (fun _ _ _ ↦ le_rfl) bot_le .stop

theorem isSOORun : P.IsSOORun f (fun _ ↦ 1) 2 e Node.root :=
  ⟨runFrom, root_mem_expansionTrees e 2, fun _ _ ↦ le_rfl⟩

/-- With `t = 2` and `h = 1`, the theorem gives an expansion of depth at least `1` among the first
two, whose cell contains the maximizer. -/
example : ∃ s < 2, () ∈ P.cell (e s).1 (e s).2 ∧ 1 ≤ (e s).1 :=
  isSOORun.exists_lt_mem_cell_and_le_fst (ℓ := ℓ) smooth boundsDiameters le_rfl (by norm_num)
    le_rfl le_rfl (by simp only [card_I, sum_const, card_range, smul_eq_mul]; norm_num)

/-- It is the second expansion, the node `(1, 0)`. -/
example : (e 1).1 = 1 := rfl

/-- With `t = 1` the hypothesis `t ≥ H (|I_0| + |I_1|) = 2` fails, and the first expansion, the
root, has depth `0`. -/
example : ¬ 1 * ∑ l ∈ range (1 + 1),
    (univ.filter fun i : Fin (1 ^ l) ↦ f () ≤ f (P.center l i) + δ l).card ≤ 1 := by
  simp only [card_I, sum_const, card_range, smul_eq_mul]
  norm_num

example : ¬ ∃ s < 1, () ∈ P.cell (e s).1 (e s).2 ∧ 1 ≤ (e s).1 := by
  rintro ⟨s, hs, -, hd⟩
  rw [Nat.lt_one_iff.1 hs] at hd
  exact absurd hd (by decide)

/-- With `h = 0`, the hypothesis `t ≥ H |I_0|` holds for `t = H = 1`, and the root, the first
expansion, has depth `0`. -/
example : ∃ s < 1, () ∈ P.cell (e s).1 (e s).2 ∧ 0 ≤ (e s).1 :=
  isSOORun.exists_lt_mem_cell_and_le_fst (ℓ := ℓ) smooth boundsDiameters le_rfl le_rfl
    (by norm_num) (Nat.zero_le _)
    (by simp only [card_I, sum_const, card_range, smul_eq_mul]; norm_num)

end CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests
