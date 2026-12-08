/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.SplayTree.Amortized

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.SplayTree.Dictionary

/-- A dictionary operation on one selected splay tree, each at one key: `access key`,
`insert key`, `delete key` or `split key`. -/
inductive Operation (α : Type u) where
  | access (key : α)
  | insert (key : α)
  | delete (key : α)
  | split (key : α)

/-- Delete by splaying the key, then splaying beyond the maximum of its left subtree.
The second component counts rotations plus one constant charge. -/
def eraseWithCost {α : Type u} [LinearOrder α] (x : α) (t : BinaryTree α) :
    BinaryTree α × ℕ :=
  let s := splay x t
  match s with
  | .nil => (.nil, rotations x t + 1)
  | .node k l r =>
      if x = k then
        let joined := match splay x l with
          | .nil => r
          | .node a ll _ => .node a ll r
        (joined, rotations x t + rotations x l + 1)
      else (s, rotations x t + 1)

/-- Execute one operation, returning all output trees and rotations plus one.
Split keeps the pivot in the lower part, partitioning into keys at most and greater than it. -/
def step {α : Type u} [LinearOrder α] (op : Operation α) (t : BinaryTree α) :
    List (BinaryTree α) × ℕ :=
  match op with
  | .access x => ([splay x t], rotations x t + 1)
  | .insert x => ([SplayTree.insert x t], rotations x t + 1)
  | .delete x =>
      let result := eraseWithCost x t
      ([result.1], result.2)
  | .split x =>
      let s := splay x t
      let parts := SplayTree.split x s
      let lower := if root? s = some x then .node x parts.1 .nil else parts.1
      ([lower, parts.2], rotations x t + 1)

/-- Set semantics of an operation on a tree `t`, read from the output trees of `step`.
For `access x`, `contains x t` is true exactly when `x ∈ t`, and the keys of the output
trees are exactly those of `t`. For `insert x`, the keys of the output trees are those of
`t` together with `x`; for `delete x`, those of `t` other than `x`. For `split x`, the
first part holds exactly the keys of `t` that are at most `x`, and the second part exactly
those greater than `x`. -/
def Correct {α : Type u} [LinearOrder α] (op : Operation α) (t : BinaryTree α) : Prop :=
  let outputs := (step op t).1
  match op with
  | .access x =>
      (contains x t = true ↔ x ∈ t) ∧
        ∀ y, (∃ s ∈ outputs, y ∈ s) ↔ y ∈ t
  | .insert x => ∀ y, (∃ s ∈ outputs, y ∈ s) ↔ y = x ∨ y ∈ t
  | .delete x => ∀ y, (∃ s ∈ outputs, y ∈ s) ↔ y ≠ x ∧ y ∈ t
  | .split x =>
      (∀ y, y ∈ outputs[0]?.getD .nil ↔ y ≤ x ∧ y ∈ t) ∧
        (∀ y, y ∈ outputs[1]?.getD .nil ↔ x < y ∧ y ∈ t)

/-- The unit-weight potential of a collection is the sum of its tree potentials. -/
noncomputable def forestPotential {α : Type u} (trees : List (BinaryTree α)) : ℝ :=
  (trees.map potential).sum

/-- Total number of keys stored across the trees, counting each dictionary separately. -/
def forestSize {α : Type u} (trees : List (BinaryTree α)) : ℕ :=
  (trees.map BinaryTree.numNodes).sum

/-- Run from one empty dictionary. A command selects a tree by index; a split replaces
that tree with both parts, so subsequent commands may select either part. -/
def run {α : Type u} [LinearOrder α] (commands : ℕ → ℕ × Operation α) :
    ℕ → List (BinaryTree α)
  | 0 => [.nil]
  | i + 1 =>
      let trees := run commands i
      let command := commands i
      let result := step command.2 (trees[command.1]?.getD .nil)
      trees.take command.1 ++ result.1 ++ trees.drop (command.1 + 1)

/-- Rotation cost plus the constant charge for the indexed operation in a run. -/
def runCost {α : Type u} [LinearOrder α] (commands : ℕ → ℕ × Operation α) (i : ℕ) : ℕ :=
  let command := commands i
  (step command.2 ((run commands i)[command.1]?.getD .nil)).2

/-- **Logarithmic amortized bounds for splay-tree dictionary operations.** A uniform
positive constant bounds each insertion, deletion, split, and access by
`C (log₂ n + 1)` rotations plus change in the unit-weight potential. Inputs are finite
binary search trees over a linearly ordered key type; `n ≥ 1` bounds their size.
Every operation has its dictionary set semantics and preserves strict search-tree order.
Insertion uses the existing splay-and-split implementation; deletion joins by splaying
past the maximum of the left subtree. Split uses the existing strict partition after
splaying and retains a present pivot in the lower part (`≤ x`, `> x`). Both output
potentials are charged. Empty trees, duplicate insertions, and absent keys are allowed.

Any legal sequence of `m` operations starting from an empty dictionary costs at most
`C (m log₂ n + m)` and keeps all trees ordered, where `n ≥ 1` bounds the largest total
number of stored keys. Both split outputs remain available; selecting a tree is a
unit-cost handle operation, and traversing the list of handles is not charged.
The cost model counts the rotations performed by the prerequisite `splay` plus one
per dictionary operation. The unit-weight instance of `access_lemma_weighted` and
the potential method underlying `balance_theorem` supply the amortized analysis.

Source: D. D. Sleator and R. E. Tarjan, "Self-Adjusting Binary Search Trees",
Journal of the ACM 32(3) (1985), 652–686, §§2–3. -/
theorem_wanted logarithmic_amortized_cost :
    ∃ C : ℝ, 0 < C ∧
      (∀ {α : Type u} [LinearOrder α] (op : Operation α) (t : BinaryTree α) (n : ℕ)
        (hordered : BinarySearchTree.Ordered t) (hn : 1 ≤ n) (hsize : t.numNodes ≤ n),
        ((step op t).2 : ℝ) + forestPotential (step op t).1 - potential t ≤
            C * (Real.logb 2 (n : ℝ) + 1) ∧
          Correct op t ∧
          ∀ s ∈ (step op t).1, BinarySearchTree.Ordered s) ∧
      (∀ {α : Type u} [LinearOrder α] (commands : ℕ → ℕ × Operation α) (m n : ℕ)
        (hn : 1 ≤ n)
        (hlegal : ∀ i < m, (commands i).1 < (run commands i).length)
        (hsize : ∀ i ≤ m, forestSize (run commands i) ≤ n),
        (∑ i ∈ Finset.range m, (runCost commands i : ℝ)) ≤
            C * ((m : ℝ) * Real.logb 2 (n : ℝ) + m) ∧
          ∀ i ≤ m, ∀ t ∈ run commands i, BinarySearchTree.Ordered t)

end Cslib.Algorithms.Lean.SplayTree.Dictionary
