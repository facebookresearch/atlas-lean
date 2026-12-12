/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.SethiUllmanIMP

/-! A right-first schedule for subtraction, tied child costs, preserved ambient registers,
and the leaf-one convention on arbitrarily tall trees. -/

namespace Cslib.Languages.SethiUllman.Tests

-- False denotes subtraction and true denotes multiplication. If the operands were
-- accidentally reversed by evaluating the right subtree first, the result would be −4.
private def op (b : Bool) (x y : ℤ) := if b then x * y else x - y
private def pair : Expr ℤ Bool := .node true (.leaf 3) (.leaf 2)
private def tree : Expr ℤ Bool := .node false (.leaf 10) pair
private def slow : Plan ℤ Bool := .leftFirst false (.load 10) pair.schedule

example : tree.need = 2 ∧ tree.schedule.peak = 2 ∧ slow.source = tree ∧ slow.peak = 3 := by decide

example : tree.schedule.code =
      [.load 3, .load 2, .combine true false, .load 10, .combine false true] ∧
    run id op 2 tree.schedule.code [] = some [4] ∧ run id op 2 slow.code [] = none ∧
      run id op 3 slow.code [] = some [4] := by decide

-- Two values that were live before evaluation consume two slots throughout. Failing
-- under one register less is universal over all plans, not just the synthesized one.
example : run id op 4 tree.schedule.code [17, -5] = some [4, 17, -5] := by decide
example : ¬ ∃ p : Plan ℤ Bool,
    p.source = tree ∧ run id op 3 p.code [17, -5] = some [4, 17, -5] := by
  have h := exists_plan_run_iff tree id op 3 [17, -5]
  rw [show tree.eval id op = 4 by decide] at h
  exact fun w => (by decide : ¬ ([17, -5] : List ℤ).length + tree.need ≤ 3) (h.mp w)

-- Both children have requirement two. Either root order requires the third register.
example : (Expr.node false pair pair).need = 3 ∧
    (Plan.leftFirst false pair.schedule pair.schedule).peak = 3 ∧
    (Plan.rightFirst false pair.schedule pair.schedule).peak = 3 := by decide

private def perfect : ℕ → Expr Unit Unit
  | 0 => .leaf ()
  | n + 1 => .node () (perfect n) (perfect n)
private def chain : ℕ → Expr Unit Unit
  | 0 => .node () (.leaf ()) (.leaf ())
  | n + 1 => .node () (.leaf ()) (chain n)

example (h : ℕ) : (perfect h).need = h + 1 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [perfect, Expr.need, ih]

example (h : ℕ) : (chain h).need = 2 := by
  induction h with
  | zero => rfl
  | succ h ih => simp [chain, Expr.need, ih]

-- Boundary and malformed programs: leaves need one free register, and a binary
-- operator cannot execute with just one live value to read.
example : run id op 0 [.load 10] [] = none ∧ run id op 1 [.load 10] [] = some [10] ∧
    run id op 3 [.combine false true] [2] = none ∧ run id op 1 [] [3, 8] = none := by decide

-- Stock IMP compiles left first (three slots); the optimizing tagged machine can instead
-- use two. A stock subtraction consumes right then left and truncates at zero.
open Cslib.IMP
private abbrev impTree : AExp := .sub (.const 10) (.mul (.var 0) (.const 2))
private abbrev state : State := fun _ => 3
example : (impLeftPlan impTree).peak = 3 ∧ (impLeftPlan impTree).source.schedule.peak = 2 ∧
    run (Sum.elim id state) id 2 (impLeftPlan impTree).code [] = none ∧
    run (Sum.elim id state) id 2 (impLeftPlan impTree).source.schedule.code [] = some [4] ∧
    run (Sum.elim id state) id 4 (impLeftPlan impTree).code [17] = some [4,17] := by decide

example (a : AExp) (s : State) (stack : List ℕ) (before after : List StackMachine.Instr) :
    (StackMachine.compileA a).mapM readIMP = some (impLeftPlan a).code ∧
    StackMachine.Steps (before ++ StackMachine.compileA a ++ after) (before.length,stack,s)
      (before.length + StackMachine.alen a, a.eval s :: stack,s) :=
  ⟨(imp_compileA_spec a s 0 stack before after).1,(imp_compileA_spec a s 0 stack before after).2.2⟩

end Cslib.Languages.SethiUllman.Tests
