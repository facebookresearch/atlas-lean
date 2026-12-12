/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Multiset.Bind
public import Mathlib.Data.Multiset.AddSub
import Mathlib.Tactic

/-! # Inversion of complete rooted-subtree counts -/

@[expose] public section
namespace FringeBank

/-- **The direct child slots of a binary fork include both children with multiplicity.**
An identical pair occupies two slots; a labelled leaf has no child slots.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. Defined here. -/
def children {A : Type*} : FreeMagma A → Multiset (FreeMagma A)
  | .of _ => 0 | .mul l r => {l}+{r}

/-- **The inventory below one root counts every occurrence of every rooted subtree.**
Left and right positions are distinguished inside each ordered tree; the sum forgets
which occurrence contributed a given subtree but not how often it occurred.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
ordered parse occurrences. Defined here. -/
def fringe {A : Type*} : FreeMagma A → Multiset (FreeMagma A)
  | .of a => {FreeMagma.of a} | .mul l r => {FreeMagma.mul l r}+fringe l+fringe r

/-- **A proposed inventory is realizable exactly when it can pay for all direct child slots.**
Take a finite multiset of ordered labelled binary trees. Interpret its multiplicities
as the proposed counts of subtree occurrences, not just whole roots. Demand one copy
for each child slot of each listed occurrence. The inventory comes from a forest if
and only if the demand multiset is contained in it. When this holds, subtracting that
demand gives the unique multiset of complete roots. The empty forest is included.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
full binary tree structure. The inventory law is local. Proved here. -/
theorem invert {A : Type*} [DecidableEq A] (D : Multiset (FreeMagma A)) :
    let inv := fun F : Multiset (FreeMagma A) => F.bind fringe
    let slots := fun F : Multiset (FreeMagma A) => F.bind children
    (∀ F,inv F=F+slots (inv F)) ∧ ((∃ F,inv F=D) ↔ slots D≤D) ∧
      (slots D≤D → inv (D-slots D)=D ∧ ∀ F,inv F=D ↔ F=D-slots D) := by
  classical
  intro inv slots
  have one (t : FreeMagma A) : fringe t={t}+slots (fringe t) := by
    induction t with
    | ih1 a => simp [fringe,slots,children]
    | ih2 l r il ir =>
      change {FreeMagma.mul l r}+fringe l+fringe r=_
      conv_rhs => simp only [fringe,slots,Multiset.add_bind,Multiset.singleton_bind,children]
      conv_lhs => rw [il,ir]
      ac_rfl
  have roots (F : Multiset (FreeMagma A)) : inv F=F+slots (inv F) := by
    induction F using Multiset.induction_on with
    | empty => simp [inv,slots]
    | cons t s ih =>
      simp only [inv,slots,Multiset.cons_bind,Multiset.add_bind]; change fringe t+inv s=_
      rw [←Multiset.singleton_add]; calc
        _ = ({t}+slots (fringe t))+(s+slots (inv s)) := congrArg₂ (·+·) (one t) ih
        _ = _ := by dsimp only [slots,inv]; ac_rfl
  have telescope (F : Multiset (FreeMagma A)) : inv F=F+inv (slots F) := by
    induction F using Multiset.induction_on with
    | empty => simp [inv,slots]
    | cons t f ih =>
      have e : fringe t={t}+inv (children t) := by cases t <;> simp [fringe,children,inv]
      simp only [inv,slots,Multiset.cons_bind,Multiset.add_bind]; change fringe t+inv f=_
      rw [←Multiset.singleton_add]; calc
        _ = ({t}+inv (children t))+(f+inv (slots f)) := congrArg₂ (·+·) e ih
        _ = _ := by dsimp only [slots,inv]; ac_rfl
  have backward (ok : slots D≤D) : inv (D-slots D)=D := by
    apply add_right_cancel (b:=inv (slots D)); calc
      _ = inv ((D-slots D)+slots D) := (Multiset.add_bind ..).symm
      _ = inv D := by rw [tsub_add_cancel_of_le ok]
      _ = _ := telescope D
  refine ⟨roots,⟨?_,fun ok => ⟨_,backward ok⟩⟩,?_⟩
  · rintro ⟨F,rfl⟩; nth_rewrite 2 [roots F]; exact le_add_self
  · intro ok; refine ⟨backward ok,?_⟩; intro F; constructor
    · intro e; have h := roots F; rw [e] at h
      exact eq_tsub_of_add_eq h.symm
    · rintro rfl; exact backward ok

end FringeBank
