/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.BinarySearchTree.AccessModel
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.SearchTreesOnTrees

open BinarySearchTree

/-- A rooted tree on exactly `Fin n`, with node depth (the root has depth one).
The root is its own parent; all other parent edges strictly decrease depth. -/
structure RootedTree (n : ℕ) where
  root : Fin n
  parent : Fin n → Fin n
  depth : Fin n → ℕ
  root_parent : parent root = root
  root_depth : depth root = 1
  parent_depth : ∀ v, v ≠ root → depth v = depth (parent v) + 1

def Child {n : ℕ} (S : RootedTree n) (p v : Fin n) : Prop :=
  v ≠ S.root ∧ S.parent v = p

def Descendant {n : ℕ} (S : RootedTree n) (p v : Fin n) : Prop :=
  Relation.ReflTransGen (Child S) p v

def DeletedSubtree {n : ℕ} (G : SimpleGraph (Fin n)) (S : RootedTree n)
    (r : Fin n) : SimpleGraph {v : Fin n // Descendant S r v ∧ v ≠ r} :=
  G.induce {v | Descendant S r v ∧ v ≠ r}

/-- At every node, its child subtrees are exactly the connected components of its
induced subtree after deleting that node. Thus the same condition holds recursively. -/
def IsSearchTree {n : ℕ} (G : SimpleGraph (Fin n)) (S : RootedTree n) : Prop :=
  G.IsTree ∧ ∀ r,
    ∃ e : {v : Fin n // Child S r v} ≃ (DeletedSubtree G S r).ConnectedComponent,
      ∀ child v, v ∈ (e child).supp ↔ Descendant S child.val v.val

abbrev Tree {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {S : RootedTree n // IsSearchTree G S}

/-- Promote `v` over its parent `p`. A child of `v` moves under `p` exactly when its
subtree contains a neighbor of `p` in the underlying graph. Other parents are preserved. -/
def Rotates {n : ℕ} (G : SimpleGraph (Fin n)) (S T : Tree G) (v : Fin n) : Prop := by
  classical
  exact let p := S.val.parent v
    v ≠ S.val.root ∧
      T.val.root = (if p = S.val.root then v else S.val.root) ∧
      ∀ w, T.val.parent w =
        if w = v then (if p = S.val.root then v else S.val.parent p)
        else if w = p then v
        else if Child S.val v w ∧ ∃ z, Descendant S.val w z ∧ G.Adj p z then p
        else S.val.parent w

/-- Each pointer move and each rotation costs one unit. -/
inductive Primitive (n : ℕ) where
  | child (source target : Fin n)
  | parent
  | rotate

def Step {n : ℕ} {G : SimpleGraph (Fin n)} :
    Primitive n → Tree G × Fin n → Tree G × Fin n → Prop
  | .child p v, (S, x), (T, y) => T = S ∧ x = p ∧ y = v ∧ Child S.val p v
  | .parent, (S, x), (T, y) => T = S ∧ x ≠ S.val.root ∧ y = S.val.parent x
  | .rotate, (S, x), (T, y) => Rotates G S T x ∧ y = x

inductive Walk {n : ℕ} {G : SimpleGraph (Fin n)} :
    List (Primitive n) → Tree G × Fin n → Tree G × Fin n → List (Fin n) → Prop where
  | nil (s : Tree G × Fin n) : Walk [] s s [s.2]
  | cons {op ops s u t visits} :
      Step op s u → Walk ops u t visits → Walk (op :: ops) s t (s.2 :: visits)

def Access {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (ops : List (Primitive n)) (T : Tree G) : Prop :=
  ∃ last visits, Walk ops (S, S.val.root) (T, last) visits ∧ v ∈ visits

/-- The pointer restarts at the current root on every request. The cost is one
for the initial root visit plus one for each primitive operation. -/
def Serves {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) :
    List (Fin n) → List (List (Primitive n)) → Tree G → ℕ → Prop
  | [], [], T, cost => T = S ∧ cost = 0
  | v :: requests, ops :: plan, T, cost =>
      ∃ U tailCost, Access S v ops U ∧ Serves U requests plan T tailCost ∧
        cost = 1 + ops.length + tailCost
  | _, _, _, _ => False

def StaticSearch {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n)
    (ops : List (Primitive n)) : Prop :=
  (∀ op ∈ ops, ∃ p w, op = .child p w) ∧
    ∃ visits, Walk ops (S, S.val.root) (S, v) visits

def BinaryRoot {n : ℕ} (t : BinaryTree (Fin n)) (v : Fin n) : Prop :=
  ∃ l r, t = .node v l r

def BinaryChild {n : ℕ} : BinaryTree (Fin n) → Fin n → Fin n → Prop
  | .nil, _, _ => False
  | .node k l r, p, v =>
      (p = k ∧ (BinaryRoot l v ∨ BinaryRoot r v)) ∨
        BinaryChild l p v ∨ BinaryChild r p v

def ToBSTPrimitive {n : ℕ} : Primitive n → BinarySearchTree.AccessModel.Primitive
  | .child p v => if v < p then .left else .right
  | .parent => .parent
  | .rotate => .rotate

/-- The search-tree model, together with its static-search and path specializations. -/
structure Specification where
  static_search : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
    ∃ ops, StaticSearch S v ops ∧ 1 + ops.length = S.val.depth v
  rotation_exists : ∀ {n : ℕ} {G : SimpleGraph (Fin n)} (S : Tree G) (v : Fin n),
    v ≠ S.val.root → ∃ T, Rotates G S T v
  path_equiv : ∀ n : ℕ, BinarySearchTree.AccessModel.Tree n ≃ Tree (SimpleGraph.pathGraph n)
  path_root : ∀ {n : ℕ} (S : BinarySearchTree.AccessModel.Tree n),
    BinaryRoot S.tree ((path_equiv n) S).val.root
  path_child : ∀ {n : ℕ} (S : BinarySearchTree.AccessModel.Tree n) (p v : Fin n),
    Child ((path_equiv n) S).val p v ↔ BinaryChild S.tree p v
  path_serves : ∀ {n : ℕ} (S T : BinarySearchTree.AccessModel.Tree n)
      (requests : List (Fin n)) (plan : List (List BinarySearchTree.AccessModel.Primitive))
      (cost : ℕ),
    BinarySearchTree.AccessModel.Serves S requests plan T cost ↔
      ∃ treePlan : List (List (Primitive n)),
        treePlan.map (List.map ToBSTPrimitive) = plan ∧
          Serves ((path_equiv n) S) requests treePlan ((path_equiv n) T) cost

/-- **Search trees on trees.** For a finite nonempty tree `G` on `Fin n`, search trees
are rooted trees whose child subtrees correspond bijectively to the connected components
after deleting the root, recursively at every node (`IsSearchTree`). Searching starts at
the root and follows child edges to the requested vertex, paying its node depth. Depth
counts the root as one, consistently with the binary search tree access model's additional
unit per request. The dynamic model permits unit-cost pointer moves and local rotations:
promotion transfers precisely the child subtrees adjacent to the old parent (`Rotates`).
`Specification` supplies static searches, legal rotations, and a label-preserving equivalence
with strict full binary search trees when `G` is a path, including exact agreement with
`BinarySearchTree.AccessModel.Serves`. `Fin n` supplies finiteness, and `G.IsTree` supplies
connectedness and nonemptiness.

The prerequisite's `BinarySearchTree.AccessModel.Tree.positive` field requires `0 < n`,
so `BinarySearchTree.AccessModel.Tree 0` is empty. `Tree (SimpleGraph.pathGraph 0)` is also
empty, since its rooted tree would need a root in `Fin 0`. Thus `path_equiv 0` is an
equivalence between empty types, and all four path fields retain their quantification over
all `n : ℕ` consistently with the source's nonempty trees.

Source: Prosenjit Bose, Jean Cardinal, John Iacono, Grigorios Koumoutsos, Stefan Langerman,
*Competitive Online Search Trees on Trees*, SODA 2020; ACM Transactions on Algorithms
19(3), 2023, <https://arxiv.org/abs/1908.00848>. -/
def_wanted searchTreesOnTrees : Specification

end Cslib.Algorithms.Lean.SearchTreesOnTrees
