/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Budgeted ordered search with asymmetric comparison costs -/

@[expose] public section
namespace ThresholdBudget
open Finset

/-- **An ordered search policy guesses a key or asks whether the key is below a pivot.**
The two child policies correspond to true and false answers, in that order.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines binary decision trees.
Defined here. -/
inductive Policy where | guess (a : Nat) | test (p : Nat) (yes no : Policy)

/-- **An execution returns its final guess and total comparison cost.**
The fee depends both on which threshold was used and which answer was obtained.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies query-path
evaluation. Defined here. -/
def run (fee : Nat → Bool → Nat) (x : Nat) : Policy → Nat × Nat
  | .guess a => (a,0)
  | .test p l r =>
    let b := decide (x<p); let z := if b then run fee x l else run fee x r
    (z.1,fee p b+z.2)

/-- **A normalized search considers only pivots separating two nonempty residual sets.**
The clock is a recursion bound. Starting with as many units as there are candidates is
sufficient even if some comparison costs are zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives the binary decision
model. Defined here. -/
def win (Q : Finset Nat) (fee : Nat → Bool → Nat) : Nat → Finset Nat → Nat → Bool
  | 0,S,_ => decide (S.card≤1)
  | n+1,S,B => decide (S.card≤1) || decide (∃ p ∈ Q,
      let L := S.filter (· < p); let R := S.filter (p ≤ ·)
      L.Nonempty ∧ R.Nonempty ∧ fee p true≤B ∧ fee p false≤B ∧
        win Q fee n L (B-fee p true) ∧ win Q fee n R (B-fee p false))

/-- **Legal policies ask only thresholds from the given finite menu.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies queries at internal
nodes. Defined here. -/
def Legal (Q : Finset Nat) : Policy → Prop
  | .guess _ => True | .test p l r => p ∈ Q ∧ Legal Q l ∧ Legal Q r

/-- **Every budget-feasible policy can be replaced by a feasible tree of informative comparisons.**
A legal policy may ask the same comparison repeatedly, or ask one whose answer is already
known. Neither possibility lowers the required worst-case budget. Empty candidate sets
can return any guess; a singleton can return that key at cost zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary decision trees, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book defines binary decision trees.
Proved here. -/
theorem criterion (Q S : Finset Nat) (fee : Nat → Bool → Nat) (B : Nat) :
    win Q fee S.card S B ↔ ∃ t,Legal Q t ∧
      ∀ x ∈ S,(run fee x t).1=x ∧ (run fee x t).2≤B := by
  let fits (t : Policy) (s : Finset Nat) (b : Nat) := Legal Q t ∧
    ∀ x ∈ s,(run fee x t).1=x ∧ (run fee x t).2≤b
  have trivialFit {s : Finset Nat} (h : s.card≤1) (b) : ∃ t,fits t s b := by
    by_cases ne : s.Nonempty
    · obtain ⟨a,am⟩ := ne; refine ⟨.guess a,trivial,?_⟩; intro x m
      exact ⟨card_le_one.mp h a am x m,Nat.zero_le _⟩
    · exact ⟨.guess 0,trivial,fun x m => (ne ⟨x,m⟩).elim⟩
  have build (n s b) (w : win Q fee n s b=true) : ∃ t,fits t s b := by
    induction n generalizing s b with
    | zero => exact trivialFit (of_decide_eq_true w) b
    | succ n ih => simp only [win,Bool.or_eq_true,decide_eq_true_eq] at w
                   rcases w with h|⟨p,pm,_,_,fl,fr,l,r⟩; · exact trivialFit h b
                   obtain ⟨a,la,oa⟩ := ih _ _ l; obtain ⟨c,lc,oc⟩ := ih _ _ r
                   refine ⟨.test p a c,⟨pm,la,lc⟩,?_⟩; intro x m
                   by_cases xp : x<p
                   · have h := oa x (mem_filter.mpr ⟨m,xp⟩)
                     simpa [run,xp] using And.intro h.1 (by omega : fee p true+(run fee x a).2≤b)
                   · have h := oc x (mem_filter.mpr ⟨m,by omega⟩)
                     simpa [run,xp] using And.intro h.1 (by omega : fee p false+(run fee x c).2≤b)
  have cert (t : Policy) (n s b) (cap : s.card≤n) (h : fits t s b) : win Q fee n s b=true := by
    induction t generalizing n s b with
    | guess a =>
      have small : s.card≤1 := card_le_one.mpr fun x xm y ym =>
        (h.2 x xm).1.symm.trans (h.2 y ym).1
      cases n <;> simp [win,small]
    | test p l r il ir =>
      let L := s.filter (· < p); let R := s.filter (p ≤ ·)
      have left (x) (m : x ∈ L) := h.2 x (mem_filter.mp m).1
      have right (x) (m : x ∈ R) := h.2 x (mem_filter.mp m).1
      have hl (x) (m : x ∈ L) : (run fee x l).1=x ∧ fee p true+(run fee x l).2≤b := by
        simpa [run,(mem_filter.mp m).2] using left x m
      have hr (x) (m : x ∈ R) : (run fee x r).1=x ∧ fee p false+(run fee x r).2≤b := by
        simpa [run,Nat.not_lt.mpr (mem_filter.mp m).2] using right x m
      by_cases ln : L.Nonempty; swap
      · apply ir n s b cap; refine ⟨h.1.2.2,?_⟩; intro x m
        have nm : ¬x<p := fun xp => ln ⟨x,mem_filter.mpr ⟨m,xp⟩⟩
        have z := hr x (mem_filter.mpr ⟨m,by omega⟩); exact ⟨z.1,by omega⟩
      by_cases rn : R.Nonempty; swap
      · apply il n s b cap; refine ⟨h.1.2.1,?_⟩; intro x m
        have xp : x<p := by by_contra! non; exact rn ⟨x,mem_filter.mpr ⟨m,non⟩⟩
        have z := hl x (mem_filter.mpr ⟨m,xp⟩); exact ⟨z.1,by omega⟩
      have total : L.card+R.card=s.card := by
        simpa [L,R,Nat.not_lt] using card_filter_add_card_filter_not (s:=s) (fun x => x<p)
      obtain ⟨x,xm⟩ := ln; obtain ⟨y,ym⟩ := rn; have lx := hl x xm; have ry := hr y ym
      have posL := card_pos.mpr (show L.Nonempty from ⟨x,xm⟩)
      have posR := card_pos.mpr (show R.Nonempty from ⟨y,ym⟩)
      cases n with
      | zero => omega
      | succ n => simp only [win,Bool.or_eq_true,decide_eq_true_eq]; right
                  refine ⟨p,h.1.1,⟨x,xm⟩,⟨y,ym⟩,by omega,by omega,?_,?_⟩
                  · apply il n L _ (by omega)
                    exact ⟨h.1.2.1,fun a am => ⟨(hl a am).1,by have := hl a am; omega⟩⟩
                  · apply ir n R _ (by omega)
                    exact ⟨h.1.2.2,fun a am => ⟨(hr a am).1,by have := hr a am; omega⟩⟩
  exact ⟨build _ _ _,fun ⟨t,h⟩ => cert t _ _ _ le_rfl h⟩

end ThresholdBudget
