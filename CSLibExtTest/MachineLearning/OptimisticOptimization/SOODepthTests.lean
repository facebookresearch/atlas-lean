/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.OptimisticOptimization.SOODepth
public import CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

/-!
# Tests for the depth reached by SOO along an optimal branch

The partition of the one-point type with branching factor `K = 1`, all of whose cells are the
whole space, with its only semi-metric (the fixtures of the tests of the near-optimal cells), the
diameter bound `δ = 1` and a constant objective: every cell contains the maximizer, and every set
`I_l` has one element. A run of SOO with the constant
depth function `1` and budget `2` expands the root, then the node `(1, 0)`. With `t = 2` and
`h = 1`, the hypothesis `t ≥ H (|I_0| + |I_1|) = 2` holds, and the theorem gives a node of depth at
least `1` among the first two expansions, here `(1, 0)`. With `t = 1` the hypothesis fails, and
indeed the first expansion, the root, has depth `0`. With `h = 0` the conclusion always holds, by
the root.
-/

namespace CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests

open Set Finset Cslib.MachineLearning.OptimisticOptimization
open Cslib.MachineLearning.OptimisticOptimization.HierarchicalPartition
open CSLibExtTest.MachineLearning.OptimisticOptimization.NearOptimalCellsTests

-- The run and its parameters are public, for the tests of the loss of SOO.
@[expose] public section

/-- The constant diameter bound `δ = 1`. -/
def δ : ℕ → ℝ := fun _ ↦ 1

/-- The constant objective `0`. -/
def f : Unit → ℝ := fun _ ↦ 0

/-- On the one-point type every pair of points is at distance `0`. -/
theorem unitMetric_eq_zero (x y : Unit) : unitMetric x y = 0 :=
  unitMetric.eq_zero_iff.2 (Subsingleton.elim _ _)

theorem boundsDiameters : unitPartition.BoundsDiameters unitMetric δ :=
  ⟨fun _ ↦ one_pos, fun _ ↦ le_rfl, fun _ _ x _ ↦ by
    rw [unitMetric_eq_zero]
    exact zero_le_one⟩

theorem smooth : ∀ x, f x ≤ f () ∧ f () - f x ≤ unitMetric x () :=
  fun x ↦ ⟨le_rfl, by rw [unitMetric_eq_zero]; simp [f]⟩

/-- Every set `I_l` has one element. -/
theorem card_I (l : ℕ) :
    (univ.filter fun i : Fin (1 ^ l) ↦ f () ≤ f (unitPartition.center l i) + δ l).card = 1 := by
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
theorem runFrom : unitPartition.SOORunFrom f (fun _ ↦ 1) 2 e 0 := by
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

theorem isSOORun : unitPartition.IsSOORun f (fun _ ↦ 1) 2 e Node.root :=
  ⟨runFrom, root_mem_expansionTrees e 2, fun _ _ ↦ le_rfl⟩

end

/-- With `t = 2` and `h = 1`, the theorem gives an expansion of depth at least `1` among the first
two, whose cell contains the maximizer. -/
example : ∃ s < 2, () ∈ unitPartition.cell (e s).1 (e s).2 ∧ 1 ≤ (e s).1 :=
  isSOORun.exists_lt_mem_cell_and_le_fst (ℓ := unitMetric) smooth boundsDiameters le_rfl
    (by norm_num)
    le_rfl le_rfl (by simp only [card_I, sum_const, card_range, smul_eq_mul]; norm_num)

/-- It is the second expansion, the node `(1, 0)`. -/
example : (e 1).1 = 1 := rfl

/-- With `t = 1` the hypothesis `t ≥ H (|I_0| + |I_1|) = 2` fails, and the first expansion, the
root, has depth `0`. -/
example : ¬ 1 * ∑ l ∈ range (1 + 1),
    (univ.filter fun i : Fin (1 ^ l) ↦ f () ≤ f (unitPartition.center l i) + δ l).card ≤ 1 := by
  simp only [card_I, sum_const, card_range, smul_eq_mul]
  norm_num

example : ¬ ∃ s < 1, () ∈ unitPartition.cell (e s).1 (e s).2 ∧ 1 ≤ (e s).1 := by
  rintro ⟨s, hs, -, hd⟩
  rw [Nat.lt_one_iff.1 hs] at hd
  exact absurd hd (by decide)

/-- With `h = 0`, the hypothesis `t ≥ H |I_0|` holds for `t = H = 1`, and the root, the first
expansion, has depth `0`. -/
example : ∃ s < 1, () ∈ unitPartition.cell (e s).1 (e s).2 ∧ 0 ≤ (e s).1 :=
  isSOORun.exists_lt_mem_cell_and_le_fst (ℓ := unitMetric) smooth boundsDiameters le_rfl le_rfl
    (by norm_num) (Nat.zero_le _)
    (by simp only [card_I, sum_const, card_range, smul_eq_mul]; norm_num)

end CSLibExtTest.MachineLearning.OptimisticOptimization.SOODepthTests
