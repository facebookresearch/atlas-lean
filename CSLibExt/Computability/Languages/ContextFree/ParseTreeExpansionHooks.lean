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
public import Mathlib.Data.Tree.Basic
import Mathlib.Tactic

/-! # Interleaving expansion events in a binary parse tree -/

@[expose] public section
namespace ParseHooks

/-- **Encode an expansion order by child schedules and the left child's time slots.**
The tree is a `BinaryTree Unit`: each node is one positioned production occurrence, which is
expanded before either of its two branches, and `nil` branches need no expansion. Write
$|t|$ for `BinaryTree.numNodes t`. The empty tree has exactly one schedule. A schedule of a
node with branches $l$ and $r$ is a triple: a set of $|l|$ slots among $0,\dots,|l|+|r|-1$,
a schedule of $l$ and a schedule of $r$. The root acts first; the two branch schedules are
replayed in order on the chosen slots and on their complement.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
encodes the independent interleavings described after the parse-tree examples. -/
def Schedule : BinaryTree Unit → Type
  | .nil => Unit
  | .node _ l r =>
    ↥((Finset.range (l.numNodes+r.numNodes)).powersetCard l.numNodes) × Schedule l × Schedule r

private instance finiteSchedule (t : BinaryTree Unit) : Finite (Schedule t) := by
  induction t with
  | nil => exact inferInstanceAs (Finite Unit)
  | node _ l r il ir => unfold Schedule; infer_instance

/-- **Multiply the sizes of the subtrees rooted at all expansion events.**
Each event contributes one factor, namely the number of its descendants including itself.
The empty product is one and has no effect for terminal branches.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This
product expresses the loss of orderings forced by ancestor dependencies. -/
def hooks : BinaryTree Unit → Nat
  | .nil => 1 | .node _ l r => (l.numNodes+r.numNodes+1)*hooks l*hooks r

/-- **Multiplying schedule count by the subtree-size product gives the full factorial.**
For every fixed binary occurrence tree, the number of expansion schedules is the factorial
of its number of events divided exactly by the product of subtree sizes. The left and right
children are distinguished by position, even if they use identical productions and yield
the same terminal string. This counts orders for one tree, not ambiguity across trees.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.2, pp. 3–4, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The
lecture notes that independent children admit different derivation orders. The exact hook
formula for this schedule encoding is derived here. -/
theorem count (t : BinaryTree Unit) : Nat.card (Schedule t)*hooks t=t.numNodes.factorial ∧
    Nat.card (Schedule t)=t.numNodes.factorial/hooks t := by
  have pos (s : BinaryTree Unit) : 0<hooks s := by
    induction s with
    | nil => decide
    | node _ l r il ir => unfold hooks; positivity
  have law (s : BinaryTree Unit) : Nat.card (Schedule s)*hooks s=s.numNodes.factorial := by
    induction s with
    | nil => simp [Schedule,hooks,BinaryTree.numNodes,Nat.card_eq_fintype_card]
    | node _ l r il ir =>
      have bin := Nat.choose_mul_factorial_mul_factorial
        (n:=l.numNodes+r.numNodes) (k:=l.numNodes) (by omega)
      rw [Nat.add_sub_cancel_left] at bin
      simp only [Schedule,Nat.card_prod,hooks,BinaryTree.numNodes,Nat.factorial_succ,
        Nat.card_eq_finsetCard,
        Finset.card_powersetCard,Finset.card_range]
      calc
        _ = (l.numNodes+r.numNodes+1)*((l.numNodes+r.numNodes).choose l.numNodes*
            (Nat.card (Schedule l)*hooks l)*(Nat.card (Schedule r)*hooks r)) := by ring
        _ = _ := by rw [il,ir,bin]
  exact ⟨law _,Nat.eq_div_of_mul_eq_left (pos _).ne' (by simpa [Nat.mul_comm] using law t)⟩

end ParseHooks
