/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Boolean wire banks for finite-alphabet gates -/

@[expose] public section
namespace FieldGate

/-- **Evaluate an output bit of a one-hot lookup gate.**
A term for $(x,y)$ is the conjunction of the corresponding two input bits. Route it to the
output indexed by the value of the binary operation at $(x,y)$. All terms routed to a given
output are combined by OR; an empty group therefore gives false.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 14 exercises, Exercise 1, p. 265 and §14.1, p. 256,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the finite lookup
construction used here for one direction of the exercise. -/
def wires {Q : Type*} [Fintype Q] [DecidableEq Q] (op : Q → Q → Q) (a b : Q → Bool) (z : Q) :=
  decide (∃ p : Q × Q, op p.1 p.2=z ∧ a p.1=true ∧ b p.2=true)

/-- **A straight-line instruction writing one register from two named sources.**
Indices are natural numbers. Both inputs refer to the previous register bank; the target
may alias either one. A list of instructions can share intermediate results and overwrite
registers. Its operation table is fixed independently of the register contents.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 14 exercises, Exercise 1, p. 265 and §14.1, p. 256,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This supplies a register presentation
of finite-alphabet binary gates. -/
structure Gate (Q : Type*) where
  op : Q → Q → Q
  dst : Nat
  left : Nat
  right : Nat

/-- **Compile every register assignment by replacing symbols with indicator wires.**
Run the same instruction sequence on values and on Boolean wire banks. At every output
register the compiled bank has exactly the active wire indexed by the true final value.
For an alphabet of size $q$, each gate routes exactly $q^2$ ordered-pair terms across all
output OR groups together, not $q^2$ terms per output. The theorem applies to addition,
subtraction and multiplication in any fixed finite field without using field-specific laws.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 14 exercises, Exercise 1, p. 265 and §14.1, p. 256,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The exercise asks for equivalence up to
constant factors. This is the gatewise arithmetic-to-Boolean direction, counting table terms
rather than binary OR gates. -/
theorem simulate {Q : Type*} [Fintype Q] [DecidableEq Q] (gs : List (Gate Q)) (reg : Nat → Q) :
    let native := fun (r : Nat → Q) (g : Gate Q) =>
      Function.update r g.dst (g.op (r g.left) (r g.right))
    let binary := fun (r : Nat → Q → Bool) (g : Gate Q) =>
      Function.update r g.dst (wires g.op (r g.left) (r g.right))
    (∀ n z, gs.foldl binary (fun i v => decide (reg i=v)) n z = decide (gs.foldl native reg n=z)) ∧
    ∀ g ∈ gs, (∑ z : Q, (Finset.univ.filter (fun p : Q × Q => g.op p.1 p.2=z)).card) =
      Fintype.card Q*Fintype.card Q := by
  intro native binary
  have one (op : Q → Q → Q) (x y z : Q) :
      wires op (fun v => decide (x=v)) (fun v => decide (y=v)) z = decide (op x y=z) := by
    simp [wires,Prod.exists]
  constructor
  · induction gs generalizing reg with
    | nil => exact fun _ _ => rfl
    | cons g gs ih =>
      have bank : binary (fun i v => decide (reg i=v)) g =
          fun i v => decide (native reg g i=v) := by
        funext i v; by_cases e : i=g.dst <;> simp [binary,native,e,one]
      simp only [List.foldl_cons,bank]; exact ih _
  · intro g _; simpa using (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Q × Q))) (t := (Finset.univ : Finset Q))
      (f := fun p => g.op p.1 p.2) (fun _ _ => Finset.mem_univ _)).symm

end FieldGate
