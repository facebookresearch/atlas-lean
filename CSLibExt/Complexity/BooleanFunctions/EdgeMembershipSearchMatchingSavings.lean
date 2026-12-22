/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! # Adaptive search with a prescribed pair-membership graph -/

@[expose] public section
namespace PairSearch
open Finset

/-- **A bounded adaptive search splits its remaining names by an available two-name question.**
A singleton or empty candidate set needs no further inspection. Extra clock budget
can be left unused. A positive reply retains the members of the pair; a negative
reply discards them.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives decision queries. This
restricted search family is local. Defined here. -/
inductive solves {I : Type*} [DecidableEq I] (E : Finset (Finset I)) : Finset I → Nat → Prop
  | stop {s t} (few : s.card≤1) : solves E s t
  | ask {s t e} (query : e ∈ E) (yes : solves E (s ∩ e) t) (no : solves E (s \ e) t) :
      solves E s (t+1)

/-- **Disjoint permitted pairs can be removed one after another from the candidate pool.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies named input queries.
The matching witness is local. Defined here. -/
inductive pack {I : Type*} [DecidableEq I] (E : Finset (Finset I)) : Finset I → Nat → Prop
  | nil {s} : pack E s 0
  | take {s n e} (query : e ∈ E) (inside : e⊆s) (tail : pack E (s \ e) n) : pack E s (n+1)

/-- **The exact depth saving is the matching number capped by the final binary decision.**
Each query asks membership in a fixed pair, and any two potential secrets have
distinct complete reply signatures. No singleton probes are assumed. For at
least two candidates a depth budget $d$ suffices precisely when $2d$ covers
their number and some disjoint family saves enough comparisons from the generic
$n-1$ bound. In particular adding the last edge of a perfect matching need not
shorten the search: a positive reply still has to distinguish its two members.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, decision trees and input queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies query depth. The
graph-dependent matching price is local. Proved here. -/
theorem depth {I : Type*} [DecidableEq I] (E : Finset (Finset I)) (pairs : ∀ e ∈ E, e.card = 2)
    (s : Finset I) (sep : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → ∃ e ∈ E, ¬(a ∈ e ↔ b ∈ e)) (d : Nat) :
    solves E s d ↔ s.card≤1 ∨ s.card≤2*d ∧ ∃ k,pack E s k ∧ s.card≤d+1+k := by
  have mono {r t k} (p : pack E r k) (h : r⊆t) : pack E t k := by
    induction p generalizing t with
    | nil => exact .nil
    | take q i p ih => exact .take q (i.trans h) (ih (sdiff_subset_sdiff h (Subset.rfl)))
  have lower {r t} (ok : solves E r t) : r.card≤max 1 (2*t) ∧ ∃ k,pack E r k ∧ r.card≤t+1+k := by
    induction ok with
    | stop few => exact ⟨few.trans (le_max_left ..),0,.nil,by omega⟩
    | @ask s t e eq yes no hy hn =>
      have sum := card_inter_add_card_sdiff s e
      have two := pairs e eq; have bound := card_le_card (inter_subset_right (s₁:=s) (s₂:=e))
      obtain ⟨ln,k,pk,lk⟩ := hn; refine ⟨by rcases t with _|t <;> omega,?_⟩
      by_cases all : e⊆s
      · rw [inter_eq_right.mpr all,two] at sum; exact ⟨k+1,.take eq all pk,by omega⟩
      · have small : (s ∩ e).card<e.card := by
          apply card_lt_card; exact Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_right,fun z =>
            all (z ▸ inter_subset_left)⟩
        exact ⟨k,mono pk sdiff_subset,by omega⟩
  let distinct := fun (r : Finset I) => ∀ a ∈ r,∀ b ∈ r,a≠b → ∃ e ∈ E,¬(a ∈ e ↔ b ∈ e)
  have shrink r t (dr : distinct r) (low : r.card≤t+1) : solves E r t := by
    induction t generalizing r with
    | zero => exact .stop (by omega)
    | succ t ih =>
      by_cases few : r.card≤1; · exact .stop few
      obtain ⟨a,am,b,bm,ne⟩ := one_lt_card.mp (by omega : 1<r.card)
      obtain ⟨e,en,cut⟩ := dr _ am _ bm ne
      have h₁ : r ∩ e ⊂ r := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left,by
        intro eq; apply cut
        exact iff_of_true (mem_inter.mp (eq ▸ am)).2 (mem_inter.mp (eq ▸ bm)).2⟩
      have h₂ : r \ e ⊂ r := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,by
        intro eq; apply cut
        exact iff_of_false (mem_sdiff.mp (eq ▸ am)).2 (mem_sdiff.mp (eq ▸ bm)).2⟩
      have sub {u : Finset I} (q : u⊂r) : solves E u t := ih u
        (fun a m b n => dr a (q.le m) b (q.le n)) (by have := card_lt_card q; omega)
      exact .ask en (sub h₁) (sub h₂)
  constructor
  · intro h; obtain ⟨c,k,p,b⟩ := lower h; by_cases few : s.card≤1; · exact Or.inl few
    exact Or.inr ⟨by omega,k,p,b⟩
  · rintro (few|⟨cap,k,p,num⟩); · exact .stop few
    change distinct s at sep; induction p generalizing d with
    | nil => exact shrink _ _ sep (by omega)
    | @take s k e q inc p ih =>
      by_cases short : s.card≤d+1; · exact shrink s d sep short
      obtain _|d := d; · omega
      have eq := pairs e q; have ie : s ∩ e=e := inter_eq_right.mpr inc
      have n := card_inter_add_card_sdiff s e; rw [ie,eq] at n
      have left : solves E (s ∩ e) d := shrink _ _
        (fun a m b n => sep a (mem_inter.mp m).1 b (mem_inter.mp n).1) (by rw [ie,eq]; omega)
      have right := ih (d:=d) (by omega) (by omega) (fun a m b n =>
        sep a (mem_sdiff.mp m).1 b (mem_sdiff.mp n).1)
      exact .ask q left right

end PairSearch
