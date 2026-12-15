/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.TreapExpectedDepth

/-!
# Tests for the expected depth of a key in a treap

`edgeDepth` on the tree that `BinarySearchTree.fromList [2, 3, 1]` builds (keys `1`, then `3`,
then `2` are inserted), `priorityRank` on the priorities `5, 2, 9`, a valid treap storing the
keys `1, 2, 3` with these ranks (so the treap hypotheses of `key_tree_law_and_expected_depth`
hold at such an outcome), and the expected edge depths of `key_tree_law_and_expected_depth`
evaluated for three keys.
-/

@[expose] public section

set_option autoImplicit false

open scoped ENNReal

namespace Cslib.Algorithms.Lean.TreapExpectedDepthTests

open Treap

/-! `edgeDepth`: the root has depth zero, and an absent key gets the length of its search path. -/

example :
    BinarySearchTree.fromList [2, 3, 1] = .node 1 .nil (.node 3 (.node 2 .nil .nil) .nil) := by
  decide
example : edgeDepth 1 (BinarySearchTree.fromList [2, 3, 1]) = 0 := by decide
example : edgeDepth 3 (BinarySearchTree.fromList [2, 3, 1]) = 1 := by decide
example : edgeDepth 2 (BinarySearchTree.fromList [2, 3, 1]) = 2 := by decide
example : edgeDepth 4 (BinarySearchTree.fromList [2, 3, 1]) = 2 := by decide
example : edgeDepth 0 (.nil : BinaryTree ℕ) = 0 := rfl

/-! `priorityRank` counts the strictly smaller priorities. -/

private def priorities : Fin 3 → ℝ := ![5, 2, 9]

private theorem priorityRank_zero : priorityRank priorities 0 = 1 := by
  unfold priorityRank
  rw [Finset.card_filter, Fin.sum_univ_three]
  norm_num [priorities]

private theorem priorityRank_one : priorityRank priorities 1 = 0 := by
  unfold priorityRank
  rw [Finset.card_filter, Fin.sum_univ_three]
  norm_num [priorities]

private theorem priorityRank_two : priorityRank priorities 2 = 2 := by
  unfold priorityRank
  rw [Finset.card_filter, Fin.sum_univ_three]
  norm_num [priorities]

/- Ties share a rank: both copies of the smaller value have rank `0`. -/
example : priorityRank ![(1 : ℝ), 1, 3] 1 = 0 ∧ priorityRank ![(1 : ℝ), 1, 3] 2 = 2 := by
  unfold priorityRank
  constructor <;> rw [Finset.card_filter, Fin.sum_univ_three] <;> norm_num

/-! A valid min-heap treap storing the keys `1, 2, 3` with the ranks `1, 0, 2` of `priorities`.
Its key tree is the tree that `fromList` builds from the keys listed by decreasing priority, which
it inserts from the end of the list, that is, by increasing priority. -/

private def treap : Tree ℕ Unit :=
  .node (.node .empty 1 () 1 .empty) 2 () 0 (.node .empty 3 () 2 .empty)

example : Tree.Valid treap := by
  simp [treap, Tree.Valid, Tree.Ordered, Tree.HeapOrdered, Tree.AllNodes]

example : ∀ (key : ℕ) (priority : ℕ), Tree.MemNode key () priority treap ↔
    ∃ i : Fin 3, key = ![1, 2, 3] i ∧ priority = priorityRank priorities i := by
  intro key priority
  simp only [treap, Tree.MemNode, Fin.exists_fin_succ, Fin.exists_fin_zero]
  simp [priorityRank_zero, priorityRank_one, priorityRank_two]

example : Tree.keyTree treap = BinarySearchTree.fromList [3, 1, 2] := by decide
example : edgeDepth 2 (Tree.keyTree treap) = 0 ∧ edgeDepth 1 (Tree.keyTree treap) = 1 ∧
    edgeDepth 3 (Tree.keyTree treap) = 1 := by
  decide

/-! For three keys, the end keys have expected edge depth `H_1 + H_3 - 2 = 5 / 6` and the middle
key `H_2 + H_2 - 2 = 1`, in the treap and in the random binary search tree. -/

example {κ Ω : Type*} [LinearOrder κ] [MeasurableSpace Ω] (keys : Fin 3 → κ)
    (hkeys : StrictMono keys) (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] (ν : MeasureTheory.Measure ℝ)
    [MeasureTheory.IsProbabilityMeasure ν] [MeasureTheory.NoAtoms ν]
    (priorities : Fin 3 → Ω → ℝ) (hMeasurable : ∀ i, Measurable (priorities i))
    (hLaw : ∀ i, MeasureTheory.Measure.map (priorities i) μ = ν)
    (hIndependent : ProbabilityTheory.iIndepFun priorities μ) (trees : Ω → Tree κ Unit)
    (hValid : ∀ᵐ ω ∂μ, Tree.Valid (trees ω))
    (hEntries : ∀ᵐ ω ∂μ, ∀ (key : κ) (priority : ℕ),
      Tree.MemNode key () priority (trees ω) ↔
        ∃ i : Fin 3, key = keys i ∧ priority = priorityRank (fun j => priorities j ω) i) :
    (∫⁻ ω, (edgeDepth (keys 0) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) = ENNReal.ofReal (5 / 6) ∧
      (∫⁻ ω, (edgeDepth (keys 1) (Tree.keyTree (trees ω)) : ℝ≥0∞) ∂μ) = 1 ∧
      TimeM.expectedTime
        (fun xs => ({ ret := (), time := edgeDepth (keys 1) (BinarySearchTree.fromList xs) }
          : TimeM ℕ Unit))
        (TimeM.uniformPermutation (List.ofFn keys)) = 1 := by
  have h := (key_tree_law_and_expected_depth 3 (by norm_num) keys hkeys μ ν priorities
    hMeasurable hLaw hIndependent trees hValid hEntries).2
  refine ⟨(h 0).1.trans ?_, (h 1).1.trans ?_, (h 1).2.trans ?_⟩ <;>
    norm_num [harmonic, Finset.sum_range_succ]

end Cslib.Algorithms.Lean.TreapExpectedDepthTests
