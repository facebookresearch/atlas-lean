/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.W.Basic

/-!
# Rewrites of ordered ternary trees

Two adjacent branch swaps and a local transfer of a one-sided internal node generate an
equivalence relation on ordered full ternary trees. The right comb is a representative of each
equivalence class, and the number of internal nodes classifies the classes.

The combinatorial proof follows this repository's formalization of Alexander Yu. Vlasov's
paper *Mutual transformations of arbitrary ternary qubit trees by Clifford gates*,
arXiv:2404.16693v3, Section 3, in
`FormalizedPapers/QuantumInformation/Vlasov2024/TernaryQubitTrees/CliffordMoves.lean`.
-/

@[expose] public section

namespace WType

/-- The arity family for a leaf (`false`) and an internal ternary node (`true`). -/
abbrev TernaryArity : Bool → Type
  | false => PEmpty
  | true => Fin 3

/-- Ordered full ternary trees, represented by the W-type with arities zero and three. -/
abbrev Ternary := WType TernaryArity

namespace Ternary

/-- The leaf of an ordered full ternary tree. -/
def leaf : Ternary := .mk false PEmpty.elim

/-- An internal node with ordered left, middle, and right subtrees. -/
def node (left middle right : Ternary) : Ternary :=
  .mk true (Fin.cases left (Fin.cases middle fun _ => right))

/-- The number of internal nodes, excluding leaves. -/
def nodeCount : Ternary → ℕ
  | .mk false _ => 0
  | .mk true children => nodeCount (children 0) + nodeCount (children 1) +
      nodeCount (children 2) + 1

/-- A leaf has no internal nodes. -/
@[simp] theorem nodeCount_leaf : nodeCount leaf = 0 := rfl

/-- An internal node contributes one in addition to the counts of its children. -/
@[simp] theorem nodeCount_node (a b c : Ternary) :
    nodeCount (node a b c) = nodeCount a + nodeCount b + nodeCount c + 1 := rfl

/-- The right comb with the given number of internal nodes. -/
def rightComb : ℕ → Ternary
  | 0 => leaf
  | n + 1 => node leaf leaf (rightComb n)

/-- The right comb of size zero is a leaf. -/
@[simp] theorem rightComb_zero : rightComb 0 = leaf := rfl

/-- A nonempty right comb continues along the right branch. -/
@[simp] theorem rightComb_succ (n : ℕ) :
    rightComb (n + 1) = node leaf leaf (rightComb n) := rfl

/-- The right comb has the specified number of internal nodes. -/
@[simp] theorem nodeCount_rightComb (n : ℕ) : nodeCount (rightComb n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- One application of a branch swap or a local transfer, at any position in a tree.
The transfer moves an internal node with two leaf children from the left branch to the
middle branch. Its old right subtree becomes the left branch of the parent, and the
parent's old middle branch becomes the right child of the transferred node. -/
inductive Step : Ternary → Ternary → Prop
  /-- Swap the left and middle branches. -/
  | swapLeftMiddle (a b c) : Step (node a b c) (node b a c)
  /-- Swap the middle and right branches. -/
  | swapMiddleRight (a b c) : Step (node a b c) (node a c b)
  /-- Transfer an internal node from the left branch to the middle branch. -/
  | transfer (a b c) : Step (node (node leaf leaf a) b c) (node a (node leaf leaf b) c)
  /-- Perform one step in the left subtree. -/
  | left {a a'} (b c) : Step a a' → Step (node a b c) (node a' b c)
  /-- Perform one step in the middle subtree. -/
  | middle (a) {b b'} (c) : Step b b' → Step (node a b c) (node a b' c)
  /-- Perform one step in the right subtree. -/
  | right (a b) {c c'} : Step c c' → Step (node a b c) (node a b c')

/-- A single rewrite preserves the internal-node count. -/
theorem Step.nodeCount_eq {s t : Ternary} (h : Step s t) : s.nodeCount = t.nodeCount := by
  induction h <;> simp only [nodeCount_node, nodeCount_leaf] <;> omega

open Relation (EqvGen)

private theorem liftStep {f : Ternary → Ternary}
    (hf : ∀ {s t}, Step s t → Step (f s) (f t))
    {s t : Ternary} (h : EqvGen Step s t) : EqvGen Step (f s) (f t) := by
  induction h with
  | rel _ _ h => exact .rel _ _ (hf h)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

/-- Rewrite-equivalence in each child gives rewrite-equivalence of the resulting nodes. -/
theorem eqvGen_node {a a' b b' c c' : Ternary}
    (ha : EqvGen Step a a') (hb : EqvGen Step b b') (hc : EqvGen Step c c') :
    EqvGen Step (node a b c) (node a' b' c') :=
  .trans _ _ _ (liftStep (Step.left b c) ha)
    (.trans _ _ _ (liftStep (Step.middle a' c) hb) (liftStep (Step.right a' b') hc))

private theorem shiftBranch (a b : ℕ) (c : Ternary) :
    EqvGen Step (node (rightComb a) (rightComb b) c) (node leaf (rightComb (a + b)) c) := by
  induction a generalizing b with
  | zero =>
      simpa only [rightComb_zero, Nat.zero_add] using (EqvGen.refl (r := Step) _)
  | succ a ih =>
      refine .trans _ _ _ (.rel _ _ (.transfer (rightComb a) (rightComb b) c)) ?_
      simpa only [rightComb_succ, Nat.succ_eq_add_one, Nat.add_assoc, Nat.add_comm 1 b]
        using ih (b + 1)

private theorem cycleBranches (a b c : Ternary) :
    EqvGen Step (node a b c) (node b c a) :=
  .trans _ _ _ (.rel _ _ (.swapLeftMiddle a b c)) (.rel _ _ (.swapMiddleRight b a c))

private theorem mergeBranches (a b c : ℕ) :
    EqvGen Step (node (rightComb a) (rightComb b) (rightComb c))
      (rightComb (a + b + c + 1)) := by
  apply EqvGen.trans _ _ _ (shiftBranch a b (rightComb c))
  apply EqvGen.trans _ _ _ (cycleBranches leaf (rightComb (a + b)) (rightComb c))
  apply EqvGen.trans _ _ _ (shiftBranch (a + b) c leaf)
  exact .rel _ _ (.swapMiddleRight leaf (rightComb (a + b + c)) leaf)

private theorem mk_false_eq_leaf (f : TernaryArity false → Ternary) :
    WType.mk false f = leaf :=
  congrArg (WType.mk false) (funext fun i => i.elim)

private theorem mk_true_eq_node (f : Fin 3 → Ternary) :
    WType.mk true f = node (f 0) (f 1) (f 2) := by
  apply congrArg (WType.mk true)
  funext i
  refine Fin.cases rfl (Fin.cases rfl ?_) i
  intro j
  rw [Fin.eq_zero j]
  rfl

/-- Every ordered full ternary tree is rewrite-equivalent to the right comb of its size. -/
theorem eqvGen_rightComb (t : Ternary) : EqvGen Step t (rightComb t.nodeCount) := by
  induction t with
  | mk label f ih =>
      cases label with
      | false =>
          rw [mk_false_eq_leaf f]
          exact .refl _
      | true =>
          rw [mk_true_eq_node f, nodeCount_node]
          exact .trans _ _ _ (eqvGen_node (ih 0) (ih 1) (ih 2))
            (mergeBranches (nodeCount (f 0)) (nodeCount (f 1)) (nodeCount (f 2)))

/-- Rewrite-equivalence holds exactly between trees with equal internal-node counts. -/
theorem eqvGen_iff_nodeCount_eq (s t : Ternary) : EqvGen Step s t ↔ s.nodeCount = t.nodeCount := by
  constructor
  · intro h
    induction h with
    | rel _ _ h => exact h.nodeCount_eq
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    exact .trans _ _ _ (eqvGen_rightComb s) (.symm _ _ (h ▸ eqvGen_rightComb t))

end Ternary
end WType
