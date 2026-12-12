/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PairingHeap
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# Pairing-heap amortized-analysis tests

Concrete computations for `List2` size, potential, `trees`, and
`treeHp`, for `Tree.phiTree` and `Tree.len`, and for operation arity,
execution, cost, and bound values. Statement checks restate selected
potential-change and amortized bounds, binary-tree-representation
equations, instance arity fields, and well-formed-history bounds.
Examples for a concrete `List2` history check well-formedness, its
final state, assigned cost sum, bound sum, amortized cost sum, final
potential, and history bound.

The cost sums count the stated time functions. No total-runtime claim
is inferred from those functions or from the potential bounds.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.PairingHeapAnalysisTests

open PairingHeap
open Cslib.Algorithms.Lean.Amortized

variable {α : Type u} [LinearOrder α]

/-- For `a : ℕ`, `singleton2 a = some (List2.Hp.mk a [])`. -/
def singleton2 (a : ℕ) : List2.Heap ℕ := some (List2.Hp.mk a [])

example : List2.szHeap (singleton2 0) = 1 := by
  simp [singleton2, List2.szHeap, List2.szHp, List2.szList]

example : List2.szHeap (List2.merge (singleton2 0) (singleton2 1)) = 2 := by
  simp [singleton2, List2.merge, List2.link, List2.szHeap, List2.szHp, List2.szList]

example : List2.phiHeap (singleton2 0) = 0 := by
  simp [singleton2, List2.phiHeap, List2.phiHp, List2.phiList, List2.szList]

example : List2.trees [List2.Hp.mk 0 [], List2.Hp.mk 1 []] =
    BinaryTree.node 0 BinaryTree.nil (BinaryTree.node 1 BinaryTree.nil BinaryTree.nil) := by
  simp [List2.trees]

example : List2.treeHp (List2.Hp.mk 0 [List2.Hp.mk 1 []]) =
    BinaryTree.node 0 (BinaryTree.node 1 BinaryTree.nil BinaryTree.nil) BinaryTree.nil := by
  simp [List2.treeHp, List2.trees]

/-- For `a : ℕ`,
`singletonT a = BinaryTree.node a BinaryTree.nil BinaryTree.nil`. -/
def singletonT (a : ℕ) : BinaryTree ℕ :=
  BinaryTree.node a BinaryTree.nil BinaryTree.nil

example : Tree.phiTree (singletonT 0) = 0 := by
  simp [singletonT, Tree.phiTree, BinaryTree.numNodes]

example : Tree.len (singletonT 0) = 1 := by
  simp [singletonT, Tree.len]

example : PairingHeap.arityOp (PairingHeap.Op.Merge : PairingHeap.Op ℕ) = 2 := rfl

example : List2.execOp (PairingHeap.Op.Insert 0) [singleton2 1] =
    List2.insert 0 (singleton2 1) :=
  List2.execOp_insert 0 _

example : List2.costOp (PairingHeap.Op.Empty : PairingHeap.Op ℕ) [] = 0 :=
  List2.costOp_empty _

example : List2.UOp (PairingHeap.Op.Empty : PairingHeap.Op ℕ) [] = 0 :=
  List2.UOp_empty _

-- With `[LinearOrder α]`, the `List2.pass1` potential bound for every
-- `hs : List (List2.Hp α)`: `List2.phiList (List2.pass1 hs) -
-- List2.phiList hs ≤ 2 * Real.logb 2 ((List2.szList hs : ℝ) + 1) -
-- (hs.length : ℝ) + 2`.
example (hs : List (List2.Hp α)) :
    List2.phiList (List2.pass1 hs) - List2.phiList hs ≤
      2 * Real.logb 2 ((List2.szList hs : ℝ) + 1) - (hs.length : ℝ) + 2 :=
  List2.deltaPhi_pass1 hs

-- With `[LinearOrder α]`, the `List2.delMin` potential bound for every
-- `h : List2.Hp α`: `List2.phiHeap (List2.delMin (some h)) -
-- List2.phiHeap (some h) ≤
-- 2 * Real.logb 2 ((List2.szList (List2.hps h) : ℝ) + 1) -
-- ((List2.hps h).length : ℝ) + 2`.
example (h : List2.Hp α) :
    List2.phiHeap (List2.delMin (some h)) - List2.phiHeap (some h) ≤
      2 * Real.logb 2 ((List2.szList (List2.hps h) : ℝ) + 1) -
        ((List2.hps h).length : ℝ) + 2 :=
  List2.deltaPhi_delMin h

-- With `[LinearOrder α]`, the three `List2` assigned-time-plus-potential
-- bounds, with no invariant hypothesis: insert is bounded by
-- `Real.logb 2 ((List2.szHeap ho : ℝ) + 1)`, merge by
-- `2 * Real.logb 2 ((List2.szHeap ho1 : ℝ) + (List2.szHeap ho2 : ℝ) + 1)`,
-- and `delMin` by `2 * Real.logb 2 ((List2.szHeap ho : ℝ) + 1) + 4`.
-- Each example states the corresponding left-hand side in full.
example (x : α) (ho : List2.Heap α) :
    (List2.Tinsert x ho : ℝ) + List2.phiHeap (List2.insert x ho) -
      List2.phiHeap ho ≤ Real.logb 2 ((List2.szHeap ho : ℝ) + 1) :=
  List2.A_insert x ho

example (ho1 ho2 : List2.Heap α) :
    (List2.Tmerge ho1 ho2 : ℝ) + List2.phiHeap (List2.merge ho1 ho2) -
      List2.phiHeap ho1 - List2.phiHeap ho2 ≤
      2 * Real.logb 2 ((List2.szHeap ho1 : ℝ) + (List2.szHeap ho2 : ℝ) + 1) :=
  List2.A_merge ho1 ho2

example (ho : List2.Heap α) :
    (List2.TdelMin ho : ℝ) + List2.phiHeap (List2.delMin ho) -
      List2.phiHeap ho ≤ 2 * Real.logb 2 ((List2.szHeap ho : ℝ) + 1) + 4 :=
  List2.A_delMin ho

-- Binary-tree representation equations:
-- `BinaryTree.numNodes (List2.trees hs) = List2.szList hs` for every
-- `hs`, and `List2.phiHp h = Tree.phiTree (List2.treeHp h)` for every
-- `h`.
example (hs : List (List2.Hp α)) :
    BinaryTree.numNodes (List2.trees hs) = List2.szList hs :=
  List2.numNodes_trees hs

example (h : List2.Hp α) : List2.phiHp h = Tree.phiTree (List2.treeHp h) :=
  List2.phiHp_tree h

-- The arity field of `List2.pairingAmortized` at `ℕ` is
-- `PairingHeap.arityOp`.
example : (List2.pairingAmortized (α := ℕ)).arity = PairingHeap.arityOp := rfl

-- For `ot : RoseTree (PairingHeap.Op ℕ)` satisfying
-- `wf List2.pairingAmortized ot`, its assigned `cost_sum` is at most
-- its `U_sum`.
example (ot : RoseTree (PairingHeap.Op ℕ))
    (hwf : wf List2.pairingAmortized ot) :
    cost_sum List2.pairingAmortized ot ≤ U_sum List2.pairingAmortized ot :=
  List2.pairing_t_sum_le_U_sum ot hwf

/-- The concrete history
`.T PairingHeap.Op.DelMin
[.T (PairingHeap.Op.Insert 3)
  [.T (PairingHeap.Op.Insert 5) [.T PairingHeap.Op.Empty []]]]`
of type `RoseTree (PairingHeap.Op ℕ)`. -/
def hist3 : RoseTree (PairingHeap.Op ℕ) :=
  .T PairingHeap.Op.DelMin
    [.T (PairingHeap.Op.Insert 3)
      [.T (PairingHeap.Op.Insert 5) [.T PairingHeap.Op.Empty []]]]

-- The concrete history satisfies `wf List2.pairingAmortized hist3`.
example : wf List2.pairingAmortized hist3 := by
  simp [hist3, wf_mk, List2.pairingAmortized, PairingHeap.arityOp]

-- The final state of the concrete history is `singleton2 5`:
-- `state List2.pairingAmortized hist3 = singleton2 5`.
example : state List2.pairingAmortized hist3 = singleton2 5 := by
  simp [hist3, state_mk, List2.pairingAmortized, List2.execOp_empty,
    List2.execOp_insert, List2.execOp_delMin, singleton2, List2.insert,
    List2.delMin, List2.pass1, List2.pass2, List2.link]

-- The assigned cost sum of the concrete history is `3`:
-- `cost_sum List2.pairingAmortized hist3 = 3`.
example : cost_sum List2.pairingAmortized hist3 = 3 := by
  simp [hist3, cost_sum_mk, state_mk, List2.pairingAmortized,
    List2.costOp_empty, List2.costOp_insert, List2.costOp_delMin,
    List2.execOp_empty, List2.execOp_insert,
    List2.Tinsert, List2.TdelMin, List2.Tpass1, List2.Tpass2, List2.pass1,
    List2.insert, List2.link]

-- The bound sum of the concrete history is
-- `U_sum List2.pairingAmortized hist3 = 2 * Real.logb 2 3 + 5`.
example : U_sum List2.pairingAmortized hist3 = 2 * Real.logb 2 3 + 5 := by
  have hlog : Real.logb 2 ((1 : ℝ) + 1) = 1 := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num]
    exact Real.logb_self_eq_one (by norm_num)
  simp [hist3, U_sum_mk, state_mk, List2.pairingAmortized, List2.UOp_empty,
    List2.UOp_insert, List2.UOp_delMin, List2.execOp_empty,
    List2.execOp_insert, List2.szHeap, List2.szHp, List2.szList, List2.insert,
    List2.link, Real.logb_one]
  rw [show (2 : ℝ) + 1 = 3 by norm_num, hlog]
  ring

-- The amortized cost sum of the concrete history is `3`:
-- `acost_sum List2.pairingAmortized hist3 = 3`.
example : acost_sum List2.pairingAmortized hist3 = 3 := by
  simp [hist3, acost_sum_mk, acost, state_mk, List2.pairingAmortized,
    List2.costOp_empty, List2.costOp_insert, List2.costOp_delMin,
    List2.execOp_empty, List2.execOp_insert, List2.execOp_delMin,
    List2.Tinsert, List2.TdelMin, List2.Tpass1, List2.Tpass2, List2.pass1,
    List2.pass2, List2.insert, List2.delMin, List2.link, List2.phiHeap,
    List2.phiHp, List2.phiList, List2.szList, Real.logb_one]

-- The potential of the concrete history's final state is `0`:
-- `List2.phiHeap (state List2.pairingAmortized hist3) = 0`.
example : List2.phiHeap (state List2.pairingAmortized hist3) = 0 := by
  simp [hist3, state_mk, List2.pairingAmortized, List2.execOp_empty,
    List2.execOp_insert, List2.execOp_delMin, List2.phiHeap, List2.phiHp,
    List2.phiList, List2.szList, List2.insert, List2.delMin, List2.pass1,
    List2.pass2, List2.link, Real.logb_one]

-- For the concrete history, the assigned `cost_sum` is at most the
-- `U_sum`, using its well-formedness.
example : cost_sum List2.pairingAmortized hist3 ≤
    U_sum List2.pairingAmortized hist3 := by
  have hwf : wf List2.pairingAmortized hist3 := by
    simp [hist3, wf_mk, List2.pairingAmortized, PairingHeap.arityOp]
  exact List2.pairing_t_sum_le_U_sum hist3 hwf

-- With `[LinearOrder α]`, the `Tree.pass1` potential bound for every
-- `hs : BinaryTree α`: `Tree.phiTree (Tree.pass1 hs) - Tree.phiTree hs ≤
-- 2 * Real.logb 2 ((BinaryTree.numNodes hs : ℝ) + 1) -
-- (Tree.len hs : ℝ) + 2`.
example (hs : BinaryTree α) :
    Tree.phiTree (Tree.pass1 hs) - Tree.phiTree hs ≤
      2 * Real.logb 2 ((BinaryTree.numNodes hs : ℝ) + 1) - (Tree.len hs : ℝ) + 2 :=
  Tree.deltaPhi_pass1 hs

-- With `[LinearOrder α]`, for `h : BinaryTree α` satisfying
-- `Tree.isRoot h`, the assigned-time-plus-potential bound
-- `(Tree.TdelMin h : ℝ) + Tree.phiTree (Tree.delMin h) -
-- Tree.phiTree h ≤
-- 2 * Real.logb 2 ((BinaryTree.numNodes h : ℝ) + 1) + 4`.
example {h : BinaryTree α} (hr : Tree.isRoot h) :
    (Tree.TdelMin h : ℝ) + Tree.phiTree (Tree.delMin h) - Tree.phiTree h ≤
      2 * Real.logb 2 ((BinaryTree.numNodes h : ℝ) + 1) + 4 :=
  Tree.A_delMin hr

-- With `[LinearOrder α]`, for every `hs : BinaryTree α`,
-- `Tree.Tpass2 (Tree.pass1 hs) + Tree.Tpass1 hs ≤ Tree.len hs + 2`
-- in `ℕ`.
example (hs : BinaryTree α) :
    Tree.Tpass2 (Tree.pass1 hs) + Tree.Tpass1 hs ≤ Tree.len hs + 2 :=
  Tree.Tpass2_pass1_add_Tpass1 hs

-- The arity field of `Tree.pairingTreeAmortized` at `ℕ` is
-- `PairingHeap.arityOp`.
example : (Tree.pairingTreeAmortized (α := ℕ)).arity = PairingHeap.arityOp := rfl

-- For `ot : RoseTree (PairingHeap.Op ℕ)` satisfying
-- `wf Tree.pairingTreeAmortized ot`, its assigned `cost_sum` is at
-- most its `U_sum`.
example (ot : RoseTree (PairingHeap.Op ℕ))
    (hwf : wf Tree.pairingTreeAmortized ot) :
    cost_sum Tree.pairingTreeAmortized ot ≤
      U_sum Tree.pairingTreeAmortized ot :=
  Tree.pairingTree_t_sum_le_U_sum ot hwf

end PairingHeapAnalysisTests

end Cslib.Algorithms.Lean
