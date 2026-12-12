/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic

/-!
# Syntax of integer-state IMP

This while language uses states mapping strings to integers. It has floor division
rather than subtraction, and its sole arithmetic comparison is strict less-than.

## References

* Maximilian P. L. Haslbeck and Tobias Nipkow, *Hoare Logics for Time Bounds*,
  Archive of Formal Proofs (2018), release of 6 February 2026, §§1.1–1.2 and 2:
  `aexp`, `aval`, `bexp`, `bval`, and `com`.
  <https://www.isa-afp.org/entries/Hoare_Time.html>
-/

public section

namespace Cslib.TimedIMP

/-- **Arithmetic syntax of integer-state IMP.** Expressions are integer constants, string-named
variables, and binary sums, products, and quotients (Haslbeck and Nipkow, AFP §1.1, `aexp`). -/
inductive AExp where
  | const (value : Int)
  | var (name : String)
  | add (left right : AExp)
  | mul (left right : AExp)
  | div (left right : AExp)

/-- **Boolean syntax of integer-state IMP.** Expressions are the two Boolean constants, negation,
conjunction, and strict less-than between arithmetic expressions (Haslbeck and Nipkow, AFP §1.2,
`bexp`). -/
inductive BExp where
  | truth (value : Bool)
  | not (body : BExp)
  | and (left right : BExp)
  | lt (left right : AExp)

/-- **Command syntax of integer-state IMP.** Commands are skip, assignment of an arithmetic
expression to a string-named variable, sequencing, two-branch conditionals, and while loops.
Conditionals and loops have Boolean guards (Haslbeck and Nipkow, AFP §2, `com`). -/
inductive Cmd where
  | skip
  | assign (name : String) (value : AExp)
  | seq (first second : Cmd)
  | ite (guard : BExp) (thenBranch elseBranch : Cmd)
  | while (guard : BExp) (body : Cmd)

/-- **Arithmetic evaluation in integer-state IMP.** In a state `s : String → Int`, constants
retain their values, variables `x` have value `s x`, and sums and products combine the two operand
values by integer addition and multiplication. Quotients use integer floor division, including for
negative divisors, and are zero at divisor zero (Haslbeck and Nipkow, AFP §1.1, `aval`). -/
def AExp.eval : AExp → (String → Int) → Int
  | .const n, _ => n
  | .var x, s => s x
  | .add a b, s => a.eval s + b.eval s
  | .mul a b, s => a.eval s * b.eval s
  | .div a b, s => (a.eval s).fdiv (b.eval s)

/-- **Boolean evaluation in integer-state IMP.** In a state `s : String → Int`, Boolean constants
retain their values, negation and conjunction apply the corresponding Boolean operations, and an
arithmetic comparison is true exactly when the first operand evaluates to a strictly smaller integer
than the second (Haslbeck and Nipkow, AFP §1.2, `bval`). -/
def BExp.eval : BExp → (String → Int) → Bool
  | .truth b, _ => b
  | .not b, s => !b.eval s
  | .and b c, s => b.eval s && c.eval s
  | .lt a b, s => decide (a.eval s < b.eval s)

namespace AExp

/-- **Constant evaluation.** The arithmetic constant `n` evaluates to `n` in every state. -/
@[simp] theorem eval_const (n : Int) (s : String → Int) :
    (const n).eval s = n := by simp only [eval]

/-- **Variable evaluation.** The variable `x` evaluates to the integer `s x`. -/
@[simp] theorem eval_var (x : String) (s : String → Int) :
    (var x).eval s = s x := by simp only [eval]

/-- **Sum evaluation.** A sum evaluates to the sum of its operand values in the same state. -/
@[simp] theorem eval_add (a b : AExp) (s : String → Int) :
    (add a b).eval s = a.eval s + b.eval s := by simp only [eval]

/-- **Product evaluation.** A product evaluates to the product of its operand values in the same
state. -/
@[simp] theorem eval_mul (a b : AExp) (s : String → Int) :
    (mul a b).eval s = a.eval s * b.eval s := by simp only [eval]

/-- **Quotient evaluation.** A quotient evaluates to the floor of the ratio of its operand values
in the same state, or zero when the divisor evaluates to zero. -/
@[simp] theorem eval_div (a b : AExp) (s : String → Int) :
    (div a b).eval s = (a.eval s).fdiv (b.eval s) := by simp only [eval]

end AExp

namespace BExp

/-- **Boolean constant evaluation.** A Boolean constant evaluates to its own truth value in every
state. -/
@[simp] theorem eval_truth (b : Bool) (s : String → Int) :
    (truth b).eval s = b := by simp only [eval]

/-- **Negation evaluation.** Negation evaluates to the Boolean complement of its operand value. -/
@[simp] theorem eval_not (b : BExp) (s : String → Int) :
    (not b).eval s = !b.eval s := by simp only [eval]

/-- **Conjunction evaluation.** Conjunction evaluates to the Boolean conjunction of its operand
values in the same state. -/
@[simp] theorem eval_and (b c : BExp) (s : String → Int) :
    (and b c).eval s = (b.eval s && c.eval s) := by simp only [eval]

/-- **Comparison evaluation.** A less-than comparison evaluates to the Boolean decision of strict
integer inequality between the two operand values in the same state. -/
@[simp] theorem eval_lt (a b : AExp) (s : String → Int) :
    (lt a b).eval s = decide (a.eval s < b.eval s) := by simp only [eval]

end BExp

end Cslib.TimedIMP
