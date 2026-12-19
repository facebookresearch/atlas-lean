/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Descendant patterns in uniform recursive parent histories -/

@[expose] public section
namespace ParentUrn
open Finset

/-- **A history chooses the parent of each successive new vertex among the older labels.**
With $m$ existing vertices, the first parent has $m$ choices. If none exists, there
are no histories of positive length. Each valid history is equally likely under
independent uniform parent choices at the successive arrivals.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies the probabilistic
setting. Defined here. -/
abbrev Hist (m : Nat) : Nat → Type
  | 0 => Unit | k+1 => Fin m × Hist (m+1) k

/-- **The finite domain treats different parent labels as different outcomes.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source describes random choices.
Defined here. -/
@[instance_reducible] def domain (m : Nat) : (k : Nat) → Fintype (Hist m k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => letI := domain (m+1) k; inferInstanceAs (Fintype (Fin m × Hist (m+1) k))

/-- **The new last vertex inherits its parent's subtree membership.**
Older vertices retain their membership unchanged.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives probabilistic
transitions. Defined here. -/
def grow {m : Nat} (B : Finset (Fin m)) (j : Fin m) : Finset (Fin (m+1)) :=
  let lifted := B.image Fin.castSucc
  if j ∈ B then insert (Fin.last m) lifted else lifted

/-- **The trace records in arrival order whether each new vertex joins the designated subtree.**
The initial set can more generally be any union of inherited membership classes.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies the model of random
computation. Defined here. -/
def trace {m : Nat} (B : Finset (Fin m)) : (k : Nat) → Hist m k → List Bool
  | 0,_ => [] | k+1,(j,h) => decide (j ∈ B)::trace (grow B j) k h

/-- **The probability of a complete descendant pattern depends only on its number of successes.**
Given $m$ labelled old vertices of which $d$ are in the designated set, a specified
pattern with $a$ new members and $b$ nonmembers occurs in exactly the rising factorial
of $d$ of order $a$ times the rising factorial of $m-d$ of order $b$ parent histories.
Thus at a fixed attainable terminal size all choices of the successful arrival times
are equally likely. This allows zero initial members or nonmembers and empty histories.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives probabilistic
computation. Proved here. -/
theorem patterns {m : Nat} (B : Finset (Fin m)) (k : Nat) :
    let _ := domain m k
    let tally := fun v : List Bool => (univ.filter (fun h : Hist m k => trace B k h=v)).card
    (∀ v : List Bool,v.length=k → tally v=B.card.ascFactorial (v.count true)*
      (m-B.card).ascFactorial (v.count false)) ∧
    (∀ u v : List Bool,u.length=k → v.length=k → u.count true=v.count true → tally u=tally v) := by
  classical
  intro _ tally
  let inst (m k) := domain m k
  have sz {m : Nat} (B : Finset (Fin m)) (j : Fin m) :
      (grow B j).card=B.card+(if j ∈ B then 1 else 0) := by
    have inj : Function.Injective (Fin.castSucc : Fin m → Fin (m+1))  :=
      fun a b e => Fin.ext (congrArg (Fin.val (n:=m+1)) e)
    have miss : Fin.last m ∉ B.image Fin.castSucc := by
      intro h; obtain ⟨i,_,e⟩ := mem_image.mp h; have := congrArg Fin.val e; simp at this; omega
    by_cases hit : j ∈ B <;>
      simp [grow,hit,card_insert_of_notMem miss,card_image_of_injective _ inj]
  have formula (m k) (B : Finset (Fin m)) (w : List Bool) (len : w.length=k) :
      (univ.filter (fun h : Hist m k => trace B k h=w)).card=
        B.card.ascFactorial (w.count true)*(m-B.card).ascFactorial (w.count false) := by
    induction w generalizing m k with
    | nil => subst k; simp [trace,Hist]
    | cons b w ih =>
      subst k; rw [card_filter]; change (∑ z : Fin m × Hist (m+1) w.length,_) = _
      rw [Fintype.sum_prod_type]
      change (∑ j : Fin m,∑ h : Hist (m+1) w.length,
        if (decide (j ∈ B)::trace (grow B j) w.length h)=b::w then (1:Nat) else 0)=_
      simp only [List.cons.injEq]
      have inner (j : Fin m) : (∑ h : Hist (m+1) w.length,
          if decide (j ∈ B)=b ∧ trace (grow B j) w.length h=w then 1 else 0 : Nat)=
          if decide (j ∈ B)=b then (grow B j).card.ascFactorial (w.count true)*
            (m+1-(grow B j).card).ascFactorial (w.count false) else 0 := by
        have e := ih _ _ (grow B j) rfl; rw [card_filter] at e
        by_cases eq : decide (j ∈ B)=b <;> simp [eq,e]
      simp only [inner]; have cap : B.card≤m := by simpa using card_le_univ B
      have out : (univ.filter (fun i => i ∉ B)).card=m-B.card := by
        rw [show univ.filter (fun i => i ∉ B)=univ \ B by ext; simp,
          card_sdiff_of_subset (subset_univ _)]
        simp
      let a := w.count true; let d := w.count false
      have up (v t : Nat) : v*(v+1).ascFactorial t=v.ascFactorial (t+1) := by
        rw [Nat.ascFactorial_succ]; exact Nat.succ_ascFactorial v t
      cases b with
      | false =>
        have per (j : Fin m) : (if decide (j ∈ B)=false then (grow B j).card.ascFactorial a*
            (m+1-(grow B j).card).ascFactorial d else 0)=
            (if j ∉ B then B.card.ascFactorial a*(m-B.card+1).ascFactorial d else 0) := by
          by_cases jm : j ∈ B <;> simp [jm,sz,show m+1-B.card=m-B.card+1 by omega]
        rw [sum_congr rfl (fun j _ => per j)]
        have finish : (m-B.card)*(B.card.ascFactorial a*(m-B.card+1).ascFactorial d)=
            B.card.ascFactorial a*(m-B.card).ascFactorial (d+1) := by rw [mul_left_comm,up]
        simpa [sum_ite,out,a,d] using finish
      | true =>
        have per (j : Fin m) : (if decide (j ∈ B)=true then (grow B j).card.ascFactorial a*
            (m+1-(grow B j).card).ascFactorial d else 0)=
            (if j ∈ B then (B.card+1).ascFactorial a*(m-B.card).ascFactorial d else 0) := by
          by_cases jm : j ∈ B <;> simp [jm,sz]
        rw [sum_congr rfl (fun j _ => per j)]
        have finish : B.card*((B.card+1).ascFactorial a*(m-B.card).ascFactorial d)=
            B.card.ascFactorial (a+1)*(m-B.card).ascFactorial d := by rw [←mul_assoc,up]
        simpa [a,d] using finish
  have count (v : List Bool) : v.count true+v.count false=v.length := by
    induction v with | nil => rfl | cons b v ih => cases b <;> simp <;> omega
  refine ⟨fun v len => formula m k B v len,?_⟩; intro u v lu lv same
  change (univ.filter _).card=(univ.filter _).card; rw [formula m k B u lu,formula m k B v lv,same]
  have a := count u; have b := count v; rw [show u.count false=v.count false by omega]

end ParentUrn
