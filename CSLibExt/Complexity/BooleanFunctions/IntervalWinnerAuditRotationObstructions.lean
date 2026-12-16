/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-! # Breaking a range-winner audit of a Cartesian hierarchy -/

@[expose] public section
namespace RangeAudit
open Relation Finset

/-- **A report survives if its winner remains ahead of every other window member.**
Set membership describes the indices inside the queried interval. The reference
Cartesian node that answers a range is an ancestor of all its members. Priorities
are distinct, and lower priorities win.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies queries. The
range-winner survival predicate is local. Defined here. -/
def kept {I J : Type*} (members : J → Finset I) (winner : J → I) (p : I → Nat) j :=
  ∀ x ∈ members j,x≠winner j → p (winner j)<p x

/-- **The cheapest way to hide a different heap hierarchy exposes a single parent-child edge.**
A reference priority ranking increases along every link of a named parent-child
tree. A range answer gives only its winning node, not the relative order of the
other indices. Charge any nonnegative price for losing each of finitely many named reports. A rival
ranking changing the heap hierarchy within budget exists exactly when all reports
won by some parent and containing its child fit within the budget. For every such
edge there is a distinct-priority rival that fails exactly those reports. The
criterion uses the ancestor property of the windows and works without all ranges
being measured.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies input queries. The
sharp erasure budget and its rival priority assignment are local. Proved here. -/
theorem margin {I J : Type*} [DecidableEq I] [Fintype J] (link : I → I → Prop)
    (parent : ∀ p q c, link p c → link q c → p = q)
    (rank : I → Nat) (uniq : Function.Injective rank)
    (sorted : ∀ p c, link p c → rank p < rank c) (window : J → Finset I) (win : J → I)
    (ancestor : ∀ j x, x ∈ window j → ReflTransGen link (win j) x) (fee : J → Nat) :
    let cross := fun p c j => win j=p ∧ c ∈ window j
    let cost := fun (b : J → Bool) => ∑ j,if b j then fee j else 0
    let bad := fun (f : I → Nat) j => ¬kept window win f j
    (∀ p c,link p c → ∃ f : I → Nat,Function.Injective f ∧ f c<f p ∧
      ∀ j,bad f j ↔ cross p c j) ∧
      ∀ b,(∃ f : I → Nat,Function.Injective f ∧ (∃ p c,link p c ∧ f c<f p) ∧
        cost (fun j => @decide (bad f j) (Classical.propDecidable _))≤b) ↔
        ∃ p c,link p c ∧ cost (fun j => decide (cross p c j))≤b := by
  classical
  intro cross cost bad
  have weak {p c} (path : ReflTransGen link p c) : rank p≤rank c := by
    induction path with | refl => rfl | tail _ step ih => exact ih.trans (sorted _ _ step).le
  have strict {p c} (ne : p≠c) (path : ReflTransGen link p c) : rank p<rank c :=
    lt_of_le_of_ne (weak path) (uniq.ne ne)
  have rival p c (edge : link p c) : ∃ f : I → Nat,Function.Injective f ∧ f c<f p ∧
      ∀ j,bad f j ↔ cross p c j := by
    let f := fun i => if i=c then 2*rank p else 2*rank i+1
    have ne : p≠c := fun e => (sorted _ _ edge).ne (congrArg rank e)
    have flip : f c<f p := by simp [f,ne]
    refine ⟨f,?_,flip,?_⟩
    · intro a b eq; dsimp [f] at eq; split_ifs at eq <;> first | omega | grind [Function.Injective]
    · intro j; constructor
      · intro fails; by_contra off; apply fails; intro x mem nw; have path := ancestor _ _ mem
        have old := strict nw.symm path
        by_cases wc : win j=c
        · rw [wc] at old nw ⊢; have pc := sorted _ _ edge; simp [f,nw]; omega
        · by_cases xc : x=c
          · subst x; have wp : win j≠p := fun eq => off ⟨eq,mem⟩
            rcases path.cases_tail with eq|⟨y,prior,last⟩; · exact False.elim (wc eq.symm)
            have eq := parent _ _ _ last edge; subst y; have le := strict wp prior
            simp [f,wc]; omega
          · simp [f,wc,xc]; omega
      · rintro ⟨wp,cm⟩ yes; have v := yes c cm (by rw [wp]; exact ne.symm); rw [wp] at v; omega
  refine ⟨rival,?_⟩; intro b; constructor
  · rintro ⟨f,inj,⟨p,c,edge,flip⟩,budget⟩; refine ⟨p,c,edge,le_trans ?_ budget⟩
    apply sum_le_sum; intro j _; have hit (h : cross p c j) : bad f j := by
      rintro ok; obtain ⟨wp,cm⟩ := h
      have le := ok c cm (by rw [wp]; exact fun eq => flip.ne (congrArg f eq))
      rw [wp] at le; omega
    dsimp; split_ifs <;> grind
  · rintro ⟨p,c,e,bud⟩; obtain ⟨f,inj,flip,eq⟩ := rival p c e
    exact ⟨f,inj,⟨p,c,e,flip⟩,by simpa only [eq] using bud⟩

end RangeAudit
