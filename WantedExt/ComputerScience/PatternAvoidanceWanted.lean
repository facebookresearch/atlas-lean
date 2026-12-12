/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.CyclicPatternAvoidingStacks
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel

/-! # The pattern-avoidance conjecture for binary search trees -/

namespace Cslib.Algorithms.Lean.BinarySearchTree.AccessModel

/-- **The pattern-avoidance conjecture for binary search trees.** For every permutation
pattern `π` of `[k]`, there is a constant `C` depending only on `π` such that every
`π`-avoiding permutation access sequence on `[n]` has offline optimal cost at most `C * n`.
The bound is expressed by a legal plan of that cost, chosen with knowledge of the entire
sequence. Avoidance is classical subsequence avoidance. Keys `x : Fin n` are relabeled
as `x.val + 1`; the permutation hypothesis makes the number of accesses equal to `n`.

The initial tree is any strict full BST on `n > 0` keys, as required by `Tree n`, and its
reshaping cost is included. The linear cost of changing the initial tree is absorbed in
`C * n` for permutation inputs.

Sources: Parinya Chalermsook, Mayank Goswami, László Kozma, Kurt Mehlhorn and Thatchaphol
Saranurak, *Pattern-Avoiding Access in Binary Search Trees*, FOCS 2015, arXiv:1507.06953;
Benjamin Aram Berendsohn, László Kozma and Michal Opler, *Optimization with Pattern-Avoiding
Input*, STOC 2024, arXiv:2310.04236. -/
theorem_wanted pattern_avoidance_linear_cost {k : ℕ} (π : List ℕ)
    (hπ : π.Perm (List.range' 1 k)) :
    ∃ C : ℕ, ∀ {n : ℕ} (start : Tree n) (X : List (Fin n))
      (hX : (X.map fun x => x.val + 1).Perm (List.range' 1 n))
      (havoid : ¬ MetaMathlibExt.ContainsPatternSeq (X.map fun x => x.val + 1) π),
      ∃ (plan : List (List Primitive)) (finish : Tree n) (cost : ℕ),
        Serves start X plan finish cost ∧ cost ≤ C * n

end Cslib.Algorithms.Lean.BinarySearchTree.AccessModel
