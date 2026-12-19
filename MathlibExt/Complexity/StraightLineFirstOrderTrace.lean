/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Tactic

/-! # First-order lifting of a shared straight-line register trace -/

@[expose] public section
namespace FirstOrderTrace
open Polynomial

/-- **One division-free register instruction reads two old registers and writes a destination.**
The tag is true for multiplication and false for addition. Indices may coincide, including
the destination; both sources are read before the register update. A list of instructions
therefore models fan-out without copying the corresponding expression trees.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.1, arithmetic circuit model, p. 256; Chapter 14 exercises, Exercise 3, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This register presentation specializes
the arithmetic circuit operations to two gates. -/
structure Gate where
  product : Bool
  dst : Nat
  left : Nat
  right : Nat
  deriving Repr, DecidableEq

/-- **Evaluate the trace model on registers in any semiring.**
Only the named destination changes. The same evaluator can operate on polynomial-valued
registers to record substitution along a formal line through the input space.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.1, arithmetic circuit model, p. 256; Chapter 14 exercises, Exercise 3, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives straight-line semantics for
the source's arithmetic gates. -/
def step {R : Type*} [Semiring R] (v : Nat → R) (g : Gate) : Nat → R :=
  Function.update v g.dst (if g.product then v g.left*v g.right else v g.left+v g.right)

/-- **Track the primal value and one coefficient of variation in each register.**
Addition takes two additions for both components. Multiplication takes three products
and one sum: multiply the primals and add the two cross-products with one slope each.
No division, full Jacobian computation or expansion into monomials is required.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.1, arithmetic circuit model, p. 256; Chapter 14 exercises, Exercise 3, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is a forward coefficient
computation for one input direction. -/
def liftStep {R : Type*} [Semiring R] (v : Nat → R × R) (g : Gate) : Nat → R × R :=
  let x := v g.left; let y := v g.right
  Function.update v g.dst (if g.product then (x.1*y.1,x.1*y.2+x.2*y.1) else (x.1+y.1,x.2+y.2))

/-- **Every prefix of the lifted trace gives the constant and linear register coefficients.**
Take any instruction list over a commutative semiring. Initialize each polynomial register
with its input value plus its input direction times an indeterminate. After that list,
every lifted register agrees with the first two coefficients of the exact polynomial run.
Charging as specified, the scalar-operation total is twice the number of original gates
plus twice the number of multiplication gates. This bound covers one direction only.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §14.1, arithmetic circuit model, p. 256; Chapter 14 exercises, Exercise 3, p. 265,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text defines algebraic circuits and
mentions a derivative lemma in the exercises. This coefficient proof does not assert
simultaneous computation of all partials. -/
theorem trace {R : Type*} [CommSemiring R] (x dx : Nat → R) (gs : List Gate) :
    let p := fun i => C (x i)+C (dx i)*X
    (∀ i, (gs.foldl liftStep (fun j => (x j,dx j))) i =
      (((gs.foldl step p) i).coeff 0,((gs.foldl step p) i).coeff 1)) ∧
    (gs.map (fun g => if g.product then 4 else 2 )).sum=
      2*gs.length+2*(gs.filter (·.product)).length := by
  intro p
  let coeffs := fun (v : Nat → R[X]) (i : Nat) => ((v i).coeff 0,(v i).coeff 1)
  have sim (u : List Gate) (v : Nat → R[X]) :
      u.foldl liftStep (coeffs v)=coeffs (u.foldl step v) := by
    induction u generalizing v with
    | nil => rfl
    | cons g u ih =>
      have same : liftStep (coeffs v) g=coeffs (step v g) := by
        funext i; by_cases eq : i=g.dst
        · subst i; cases h : g.product <;> simp [coeffs,liftStep,step,h,Polynomial.mul_coeff_one]
        · simp [coeffs,liftStep,step,Function.update_of_ne eq]
      simpa only [List.foldl_cons,same] using ih (step v g)
  have base : (fun i => (x i,dx i))=coeffs p := by funext i; simp [coeffs,p]
  constructor
  · intro i; rw [base,sim]
  · induction gs with
    | nil => rfl
    | cons g gs ih => cases h : g.product <;> simp [h,Nat.mul_add] <;> omega

end FirstOrderTrace
