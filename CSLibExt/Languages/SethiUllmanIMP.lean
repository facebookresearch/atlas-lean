/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SethiUllman
public import CSLibExt.Languages.IMP.StackMachine

/-! # The fixed left-first IMP compiler and the bounded arithmetic evaluator

IMP has natural arithmetic, including truncated subtraction. Its arithmetic compiler emits
left-first code; it has neither a reversed-subtraction instruction nor a capacity check.
-/
namespace Cslib.Languages.SethiUllman
open Cslib.IMP

/-- **The expression compiler's left-first plan.** Literals and variable reads are distinct
loads. Addition, truncated subtraction and multiplication retain the two source operands.
This plan represents the fixed IMP compiler, not the optimizing schedule.

Source: the expression-tree evaluation model in Hackl, Heuberger and Prodinger,
[§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4); the compiler identification is derived here. -/
@[expose] public def impLeftPlan : AExp → Plan (ℕ ⊕ ℕ) (ℕ → ℕ → ℕ)
  | .const n => .load (.inl n)
  | .var x => .load (.inr x)
  | .add l r => .leftFirst Nat.add (impLeftPlan l) (impLeftPlan r)
  | .sub l r => .leftFirst Nat.sub (impLeftPlan l) (impLeftPlan r)
  | .mul l r => .leftFirst Nat.mul (impLeftPlan l) (impLeftPlan r)

/-- **Interpret an arithmetic IMP instruction on live values.** A push or variable read is
a load, and each arithmetic instruction consumes its right operand from the top of the stack.
Non-arithmetic instructions are rejected rather than erased.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for binary
expression evaluation; this instruction correspondence is specific to the IMP machine. -/
@[expose] public def readIMP : StackMachine.Instr → Option (Instr (ℕ ⊕ ℕ) (ℕ → ℕ → ℕ))
  | .push n => some (.load (.inl n))
  | .load x => some (.load (.inr x))
  | .add => some (.combine Nat.add false)
  | .sub => some (.combine Nat.sub false)
  | .mul => some (.combine Nat.mul false)
  | _ => none

private theorem value (a : AExp) (s : State) :
    (impLeftPlan a).source.eval (Sum.elim id s) id = a.eval s := by
  induction a <;> simp_all [impLeftPlan, Plan.source, Expr.eval, AExp.eval]

/-- **Exact live-stack capacity of IMP's compiled arithmetic segment.** Reading the stock
compiler's instructions gives precisely the left-first plan. Its bounded execution succeeds
at the caller's stack length plus the fixed-order peak, and at every larger capacity; on
success it has the same final stack and state as the stock, unbounded machine segment. This
does not give the stock machine a right-first subtraction instruction.

Source: Hackl et al., [§2, p. 4](https://arxiv.org/pdf/1602.06200v2#page=4), for the
register interpretation; the correspondence with compiled IMP code is proved here. -/
public theorem imp_compileA_spec (a : AExp) (s : State) (cap : ℕ) (stack : List ℕ)
    (before after : List StackMachine.Instr) :
    (StackMachine.compileA a).mapM readIMP = some (impLeftPlan a).code ∧
    run (Sum.elim id s) id cap (impLeftPlan a).code stack =
      (if stack.length + (impLeftPlan a).peak ≤ cap then some (a.eval s :: stack) else none) ∧
    StackMachine.Steps (before ++ StackMachine.compileA a ++ after) (before.length, stack, s)
      (before.length + StackMachine.alen a, a.eval s :: stack, s) := by
  refine ⟨?_, by rw [Plan.run_code, value], StackMachine.compileA_runs⟩
  induction a <;>
    simp_all [StackMachine.compileA, impLeftPlan, readIMP, Plan.code, List.mapM_append]

end Cslib.Languages.SethiUllman
