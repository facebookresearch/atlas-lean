/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-! # Linear feasibility for a fixed Boolean circuit input -/

@[expose] public section
namespace RealGate

/-- **Binary gates with indices in a previously computed register list.**
A new gate prepends its value to the register list. Out-of-range inputs denote zero. A wire
may be referenced any number of times; the program order is a topological evaluation order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 15, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These instructions specify the
circuit-value instance of the exercise. -/
inductive Gate where | conj (i j : Nat) | disj (i j : Nat) | neg (i : Nat)
  deriving Repr, DecidableEq

private abbrev bit (b : Bool) : ℝ := if b then 1 else 0
private def eval (x : List Bool) : Gate → Bool
  | .conj i j => x[i]?.getD false && x[j]?.getD false
  | .disj i j => x[i]?.getD false || x[j]?.getD false
  | .neg i => !x[i]?.getD false

/-- **Linear constraints on one real gate output.**
For AND take upper bounds by both operands and lower bounds by zero and their sum minus one.
For OR take lower bounds by both operands and upper bounds by one and their sum. Negation
is the equality to one minus its operand. No integrality condition is placed on the result.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 15, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source hints at encoding gates with
real inequalities. These constraint sets are supplied here for evaluation on fixed Boolean
inputs. -/
def allows (xs : List ℝ) (g : Gate) (v : ℝ) : Prop := match g with
  | .conj i j => let a := xs[i]?.getD 0; let b := xs[j]?.getD 0
                 0 ≤ v ∧ a+b-1 ≤ v ∧ v ≤ a ∧ v ≤ b
  | .disj i j => let a := xs[i]?.getD 0; let b := xs[j]?.getD 0
                 a ≤ v ∧ b ≤ v ∧ v ≤ 1 ∧ v ≤ a+b
  | .neg i => v = 1-xs[i]?.getD 0

private theorem forced (x : List Bool) (g : Gate) (v : ℝ) :
    allows (x.map bit) g v ↔ v = bit (eval x g) := by
  have get (i : Nat) : (x.map bit)[i]?.getD 0 = bit (x[i]?.getD false) := by
    rw [List.getElem?_map]; cases x[i]? <;> rfl
  cases g with
  | conj i j =>
    simp only [allows,eval,get]; cases x[i]?.getD false <;> cases x[j]?.getD false <;>
      constructor <;> first | (rintro rfl; norm_num [bit]) |
        (rintro ⟨a,b,c,d⟩; norm_num [bit] at *; linarith)
  | disj i j =>
    simp only [allows,eval,get]; cases x[i]?.getD false <;> cases x[j]?.getD false <;>
      constructor <;> first | (rintro rfl; norm_num [bit]) |
        (rintro ⟨a,b,c,d⟩; norm_num [bit] at *; linarith)
  | neg i => simp only [allows,eval,get]; cases x[i]?.getD false <;> norm_num [bit]

/-- **Feasibility of an entire real-valued gate trace.**
Starting with the specified registers, check one real witness per gate, extending the
registers by previously checked witnesses. An extra or missing witness is rejected.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 15, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Following the exercise's hint, this
collects the constraints defined here by `allows` in topological order. -/
def feasible : List Gate → List ℝ → List ℝ → Prop
  | [],_,ys => ys=[]
  | _::_,_,[] => False
  | g::gs,x,y::ys => allows x g y ∧ feasible gs (y::x) ys

/-- **Compute the Boolean trace in gate order.**
Starting at a Boolean input list, emit each gate's output and make it available to later
gates before evaluating the remaining instructions. The trace has one output per gate.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 15, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies the Boolean reference
values for the linear encoding. -/
@[no_expose] def trace : List Gate → List Bool → List Bool
  | [],_ => []
  | g::gs,x => let b := eval x g; b::trace gs (b::x)

/-- **Real feasibility forces exactly the Boolean trace.**
For every fixed Boolean input, a proposed real list satisfies the gate constraints exactly
when it is the list of computed bits embedded as zeros and ones. Thus requiring the last
output to equal one, in a nonempty program, is feasible precisely when that output is true.
The equivalence makes no assertion for fractional input values.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 6 exercises, Exercise 15, p. 114,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This verifies the gate encoding
suggested by the exercise; it does not implement parallel linear programming. -/
theorem unique_trace (gs : List Gate) (x : List Bool) (ys : List ℝ) :
    feasible gs (x.map (fun b => if b then 1 else 0)) ys ↔
      ys = (trace gs x).map (fun b => if b then 1 else 0) := by
  induction gs generalizing x ys with
  | nil => simp [trace,feasible]
  | cons g gs ih => cases ys with
    | nil => simp [trace,feasible]
    | cons y ys =>
      change (allows (x.map bit) g y ∧ feasible gs (y::x.map bit) ys) ↔
        y::ys = bit (eval x g)::(trace gs (eval x g::x)).map bit
      rw [forced,List.cons.injEq]; constructor <;> rintro ⟨rfl,h⟩
      · exact ⟨rfl,(ih _ _).1 h⟩
      · exact ⟨rfl,(ih _ _).2 h⟩

end RealGate
