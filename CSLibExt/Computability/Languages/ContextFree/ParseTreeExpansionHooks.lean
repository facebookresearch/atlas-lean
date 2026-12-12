/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Prod
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-! # Interleaving expansion events in a binary parse tree -/

@[expose] public section
namespace ParseHooks

/-- **A tree of positioned expansion events, with empty branches denoting no expansion.**
Every node consumes one production occurrence before either of its two branches can be
expanded. Empty branches may represent terminals; choices of grammar rule are already
fixed in the tree and are not counted anew.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture distinguishes a parse tree from the orders that expand its occurrences. -/
inductive Shape where | empty | node (left right : Shape)

/-- **Count the positioned production occurrences in the whole tree.**
The root contributes one even for a production whose children require no further expansion.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
counts events, rather than the terminal length of a yield. -/
def nodes : Shape → Nat | .empty => 0 | .node l r => nodes l+nodes r+1

/-- **Encode an expansion order by child schedules and the left child's time slots.**
The root acts first. Of the remaining consecutive slots, select exactly as many as there
are events on the left; replay the two schedules in order on these slots and their
complement. The empty shape admits exactly one schedule.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
encodes the independent interleavings described after the parse-tree examples. -/
def Schedule : Shape → Type
  | .empty => Unit
  | .node l r =>
    ↥((Finset.range (nodes l+nodes r)).powersetCard (nodes l)) × Schedule l × Schedule r

private instance finiteSchedule (t : Shape) : Finite (Schedule t) := by
  induction t with
  | empty => exact inferInstanceAs (Finite Unit)
  | node l r il ir => unfold Schedule; infer_instance

/-- **Multiply the sizes of the subtrees rooted at all expansion events.**
Each event contributes one factor, namely the number of its descendants including itself.
The empty product is one and has no effect for terminal branches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
product expresses the loss of orderings forced by ancestor dependencies. -/
def hooks : Shape → Nat
  | .empty => 1 | .node l r => (nodes l+nodes r+1)*hooks l*hooks r

/-- **Multiplying schedule count by the subtree-size product gives the full factorial.**
For every fixed binary occurrence tree, the number of expansion schedules is the factorial
of its number of events divided exactly by the product of subtree sizes. The left and right
children are distinguished by position, even if they use identical productions and yield
the same terminal string. This counts orders for one tree, not ambiguity across trees.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture notes that independent children admit different derivation orders. The exact hook
formula for this schedule encoding is derived here. -/
theorem count (t : Shape) : Nat.card (Schedule t)*hooks t=(nodes t).factorial ∧
    Nat.card (Schedule t)=(nodes t).factorial/hooks t := by
  have pos (s : Shape) : 0<hooks s := by
    induction s with
    | empty => decide
    | node l r il ir => unfold hooks; positivity
  have law (s : Shape) : Nat.card (Schedule s)*hooks s=(nodes s).factorial := by
    induction s with
    | empty => simp [Schedule,hooks,nodes,Nat.card_eq_fintype_card]
    | node l r il ir =>
      have bin := Nat.choose_mul_factorial_mul_factorial
        (n:=nodes l+nodes r) (k:=nodes l) (by omega)
      rw [Nat.add_sub_cancel_left] at bin
      simp only [Schedule,Nat.card_prod,hooks,nodes,Nat.factorial_succ,
        Nat.card_eq_finsetCard,
        Finset.card_powersetCard,Finset.card_range]
      calc
        _ = (nodes l+nodes r+1)*((nodes l+nodes r).choose (nodes l)*
            (Nat.card (Schedule l)*hooks l)*(Nat.card (Schedule r)*hooks r)) := by ring
        _ = _ := by rw [il,ir,bin]
  exact ⟨law _,Nat.eq_div_of_mul_eq_left (pos _).ne' (by simpa [Nat.mul_comm] using law t)⟩

end ParseHooks
