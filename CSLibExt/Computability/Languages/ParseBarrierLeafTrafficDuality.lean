/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Frontier prices and integral terminal traffic on a capacitated tree -/

@[expose] public section
namespace BarrierFlow

/-- **Each leaf and fork carries a bound on the traffic through that occurrence.**
Children are ordered. A leaf sends any nonnegative integral load up to its own bound.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies ordered full binary parse shapes. Defined here. -/
inductive Tree where
  | leaf (cap : Nat) | fork (cap : Nat) (l r : Tree)

/-- **A traffic plan records all leaf amounts, respecting the load bound at every fork.**
Its index is the total amount through the designated subtree.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
binary tree structure. Defined here. -/
inductive Flow : Tree → Nat → Type where
  | leaf {c a} : a≤c → Flow (.leaf c) a
  | fork {c l r a b} : Flow l a → Flow r b → a+b≤c → Flow (.fork c l r) (a+b)

/-- **A frontier either selects the current node or puts a frontier on each child.**
Its price is the sum of the capacities at selected occurrences.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the binary parse shape. Defined here. -/
inductive Cut : Tree → Nat → Type where
  | leaf (c) : Cut (.leaf c) c
  | stop (c l r) : Cut (.fork c l r) c
  | split {c l r a b} : Cut l a → Cut r b → Cut (.fork c l r) (a+b)

/-- **The bottleneck value compares the current bound with what its children can carry.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered child positions. Defined here. -/
def value : Tree → Nat
  | .leaf c => c | .fork c l r => min c (value l+value r)

/-- **A selected frontier is saturated if each selected node carries its full capacity.**
Unselected nodes need not be saturated.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies rooted occurrences. Defined here. -/
def tight {t a b} (f : Flow t a) (s : Cut t b) : Prop :=
  match f,s with
  | .leaf (a:=n) (c:=c) _,.leaf _ => n=c
  | .fork (a:=n) (b:=m) (c:=c) _ _ _,.stop .. => n+m=c
  | .fork l r _,.split u v => tight l u ∧ tight r v

/-- **The least frontier price equals the greatest integral flow, with no holes below it.**
A finite ordered binary tree has arbitrary nonnegative integer capacities at every
occurrence. Every integral amount up to the bottleneck is feasible and an actual
frontier attains that price. For any particular flow and frontier the totals agree
exactly when the frontier is saturated everywhere. Zero capacities are allowed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
the tree model. Proved here. -/
theorem dual (t : Tree) :
    (∀ a,Nonempty (Flow t a) ↔ a≤value t) ∧
    IsLeast {k | Nonempty (Cut t k)} (value t) ∧
    ∀ a b,(f : Flow t a) → (s : Cut t b) → (a=b ↔ tight f s) := by
  have weak {t a b} (f : Flow t a) (s : Cut t b) : a≤b ∧ (a=b ↔ tight f s) := by
    induction f generalizing b with
    | leaf h => cases s; exact ⟨h,Iff.rfl⟩
    | @fork c l r i j lf rf cap il ir => cases s with
      | stop => exact ⟨cap,Iff.rfl⟩
      | split u v => obtain ⟨lb,le⟩ := il u; obtain ⟨rb,re⟩ := ir v
                     simp only [tight,←le,←re]; omega
  have ends (t : Tree) : Nonempty (Cut t (value t)) ∧ ∀ a≤value t,Nonempty (Flow t a) := by
    induction t with
    | leaf c => exact ⟨⟨.leaf c⟩,fun _ h => ⟨.leaf h⟩⟩
    | fork c l r il ir =>
      constructor
      · rcases le_total c (value l+value r) with le|le
        · rw [value,min_eq_left le]; exact ⟨.stop ..⟩
        · rw [value,min_eq_right le]; exact ⟨.split il.1.some ir.1.some⟩
      · intro a le; have ac := (le_min_iff.mp le).1; have sum := (le_min_iff.mp le).2
        let i := min a (value l); have sub : a-i≤value r := by dsimp [i]; omega
        have eq : i+(a-i)=a := by dsimp [i]; omega
        have combined := Flow.fork (il.2 i (min_le_right ..)).some (ir.2 _ sub).some
          (show i+(a-i)≤c by omega)
        exact eq ▸ (show Nonempty (Flow (.fork c l r) (i+(a-i))) from ⟨combined⟩)
  obtain ⟨cut,flows⟩ := ends t
  exact ⟨fun a => ⟨fun f => (weak f.some cut.some).1,flows a⟩,
    ⟨cut,fun k s => (weak (flows _ le_rfl).some s.some).1⟩,fun _ _ f s => (weak f s).2⟩

end BarrierFlow
