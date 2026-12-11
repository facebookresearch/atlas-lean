/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Closest consistent endpoint labels on a bracket shape -/

@[expose] public section
namespace BracketLabels
universe u

/-- **An observed bracket forest specifies the two endpoint labels at each matched pair.**
At a pair the first subtree is the interior and the second is the remaining suffix. The
pairing and the opening and closing positions are fixed throughout the repair problem.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
bracket grammar, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text presents
balanced bracket shapes. Proved here. -/
inductive Forest (A : Type*) where
  | empty | pair (a b : A) (inside rest : Forest A)

/-- **A retyping gives one common label to the two endpoints of each matched pair.**
It changes no position, orientation or nesting. Choices for different pairs are distinct
coordinates even when the input labels coincide.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
bracket grammar, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text presents
balanced bracket shapes. Proved here. -/
def Repair {A : Type u} : Forest A → Type u
  | .empty => PUnit | .pair _ _ l r => A × Repair l × Repair r

/-- **The loss counts individual endpoints whose repaired label differs from the input.**
The cost of each substituted symbol is one; deletion, insertion and rematching are not
permitted operations.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
bracket grammar, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text presents
balanced bracket shapes. Proved here. -/
def loss {A : Type*} [DecidableEq A] : (t : Forest A) → Repair t → Nat
  | .empty,_ => 0
  | .pair a b l r,(c,x,y) => (decide (c≠a)).toNat+(decide (c≠b)).toNat+loss l x+loss r y

/-- **The disagreement count is the number of matched pairs with unequal observed labels.**
The empty forest has zero disagreements and one empty repair.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
bracket grammar, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text presents
balanced bracket shapes. Proved here. -/
def defects {A : Type*} [DecidableEq A] : Forest A → Nat
  | .empty => 0 | .pair a b l r => (decide (a≠b)).toNat+defects l+defects r

/-- **A forest with $d$ disagreeing pairs has minimum loss $d$ and exactly $2^d$ minimizers.**
An optimal retyping leaves equal endpoints unchanged and assigns either original label
at each disagreeing pair. The label type has decidable equality and need not be finite.
In particular, adding further available labels cannot decrease the distance or increase
the number of minimizers.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
bracket grammar, p. 8; Lecture 1, Exercise 27, p. 16,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text presents
balanced bracket shapes. Proved here. -/
theorem nearest {A : Type*} [DecidableEq A] (t : Forest A) :
    (∀ x, defects t≤loss t x) ∧ (∃ x, loss t x=defects t) ∧
    Nat.card {x : Repair t // loss t x=defects t}=2^(defects t) := by
  classical
  have localLaw (a b c : A) : (decide (a≠b)).toNat≤(decide (c≠a)).toNat+(decide (c≠b)).toNat ∧
      ((decide (a≠b)).toNat=(decide (c≠a)).toNat+(decide (c≠b)).toNat ↔ c=a ∨ c=b) := by
    by_cases ab : a=b <;> by_cases ac : c=a <;> by_cases bc : c=b <;> simp_all
  induction t with
  | empty => simp [defects,loss,Repair]
  | pair a b l r il ir =>
    let opts : Finset A := {a,b}
    have opt (c : A) : c ∈ opts ↔ c=a ∨ c=b := by simp [opts]
    have form (c : A) (x : Repair l) (y : Repair r) :
        loss (.pair a b l r) (c,x,y)=defects (.pair a b l r) ↔
        c ∈ opts ∧ loss l x=defects l ∧ loss r y=defects r := by
      have ⟨le,eq⟩ := localLaw a b c; have := il.1 x; have := ir.1 y; rw [opt,←eq]
      simp only [loss,defects]; omega
    let W := fun (s : Forest A) => {x : Repair s // loss s x=defects s}
    let equiv : W (.pair a b l r) ≃ (opts × W l × W r) := {
      toFun := fun ⟨⟨c,x,y⟩,h⟩ =>
        (⟨c,((form ..).1 h).1⟩,⟨x,((form ..).1 h).2.1⟩,⟨y,((form ..).1 h).2.2⟩)
      invFun := fun ⟨c,x,y⟩ => ⟨(c.val,x.val,y.val),(form ..).2 ⟨c.property,x.property,y.property⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
    refine ⟨?_,?_,?_⟩
    · rintro ⟨c,x,y⟩; have := (localLaw a b c).1; have := il.1 x; have := ir.1 y
      simp only [loss,defects]; omega
    · obtain ⟨x,hx⟩ := il.2.1; obtain ⟨y,hy⟩ := ir.2.1
      exact ⟨(a,x,y),(form ..).2 ⟨by simp [opts],hx,hy⟩⟩
    · change Nat.card (W (.pair a b l r))=_
      rw [Nat.card_congr equiv,Nat.card_prod,Nat.card_prod]; dsimp only [W]
      rw [il.2.2,ir.2.2,Nat.card_eq_fintype_card,Fintype.card_coe]
      by_cases e : a=b <;> simp [defects,opts,e,pow_add,Nat.mul_assoc]

end BracketLabels
