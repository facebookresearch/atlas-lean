/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sigma
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Named cyclic bit schedules with bounded gaps between successes -/

@[expose] public section
namespace DryGaps
open Finset

/-- **Each success records the number of failures since its predecessor in the linear readout.**
The first gap starts at clock zero. The separate final number counts trailing failures.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary outcomes.
Defined here. -/
def gaps : List Bool → List Nat × Nat
  | [] => ([],0)
  | true::s => let t := gaps s; (0::t.1,t.2)
  | false::s => match gaps s with | ([],r) => ([],r+1) | (l::u,r) => ((l+1)::u,r)

/-- **Decoding inserts one success after each listed dry interval, then the final failures.**

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook describes acceptance under
random choices. Defined here. -/
def word : List Nat → Nat → List Bool
  | [],r => List.replicate r false | l::u,r => List.replicate l false++true::word u r

/-- **The internal menu enumerates bounded failure counts for a fixed number of gaps.**
A later total-sum filter selects the required bounded compositions.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives Boolean acceptance
values. Defined here. -/
def menu (B : Nat) : Nat → Finset (List Nat)
  | 0 => {[]} | m+1 => ((range (B+1)) ×ˢ menu B m).image (fun p => p.1::p.2)

/-- **A nonempty-success word obeys its cyclic bound when all internal and wrap gaps fit.**
The wrap gap consists of both terminal runs of failures; clocks are named rather than
identified up to rotation. A word with no successes is outside this definition.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary acceptance.
Defined here. -/
def safe (B : Nat) (s : List Bool) := match gaps s with
  | ([],_) => False | (l::u,r) => l+r≤B ∧ ∀ v ∈ u,v≤B

/-- **The inventory counts bounded cyclic schedules with a factor for the placement of clock zero.**
With $m+1$ successes and $n$ failures, a wrap gap of length $w$ has $w+1$ splits between
leading and trailing failures. The $m$ internal gaps use the remaining $n-w$ failures.
Every named schedule appears exactly once. The formula includes a single success, no
failures, and an impossible zero bound with positive failure count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic Turing machines, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The textbook describes computations
whose transitions are chosen by fair coin flips. Proved here. -/
theorem census (m n B : Nat) :
    ∃ W : Finset (List Bool),
      (∀ s,s ∈ W ↔ s.count true=m+1 ∧ s.count false=n ∧ safe B s) ∧
      W.card=∑ w ∈ range (min B n+1),(w+1)*((menu B m).filter (fun u => u.sum=n-w)).card := by
  classical
  have before (l r : Nat) (u : List Nat) (s : List Bool) (h : gaps s=(u,r)) :
      gaps (List.replicate l false++true::s)=(l::u,r) := by
    induction l with
    | zero => simp [gaps,h]
    | succ l ih => rw [List.replicate_succ,List.cons_append,gaps,ih]
  have invert (u : List Nat) (r : Nat) : gaps (word u r)=(u,r) := by
    induction u with
    | nil => induction r with
      | zero => rfl
      | succ r ih =>
        change gaps (List.replicate (r+1) false)=([],r+1)
        change gaps (List.replicate r false)=([],r) at ih
        rw [List.replicate_succ,gaps,ih]
    | cons l u ih => exact before _ _ _ _ ih
  have spell (s : List Bool) : word (gaps s).1 (gaps s).2=s := by
    induction s with
    | nil => rfl
    | cons b s ih => cases e : gaps s with
      | mk u r => rw [e] at ih; cases b with
        | true => simpa [gaps,e,word] using congrArg (true::·) ih
        | false => cases u <;> simpa [gaps,e,word,List.replicate_succ] using congrArg (false::·) ih
  have counts (u : List Nat) (r : Nat) : (word u r).count true=u.length ∧
      (word u r).count false=u.sum+r := by
    induction u with
    | nil => simp [word,List.count_replicate]
    | cons l u ih => simp [word,List.count_append,List.count_replicate,ih,Nat.add_assoc]
  have listing (k u) : u ∈ menu B k ↔ u.length=k ∧ ∀ v ∈ u,v≤B := by
    induction k generalizing u with
    | zero => cases u <;> simp [menu]
    | succ k ih => cases u with
      | nil => simp [menu]
      | cons v u => simp [menu,ih]; grind
  let D := (range (min B n+1)).sigma fun w =>
    (range (w+1)) ×ˢ (menu B m).filter (fun u => u.sum=n-w)
  let make (p : (w : Nat) × (Nat × List Nat)) := word (p.2.1::p.2.2) (p.1-p.2.1)
  have bounds (p) (pm : p ∈ D) : p.1≤min B n ∧ p.2.1≤p.1 ∧ p.2.2.length=m ∧
      (∀ v ∈ p.2.2,v≤B) ∧ p.2.2.sum=n-p.1 := by
    simpa [D,listing,and_assoc] using pm
  refine ⟨D.image make,?_,?_⟩
  · intro s; constructor
    · rintro sm; obtain ⟨⟨w,l,u⟩,pm,rfl⟩ := mem_image.mp sm
      have ⟨h,le,len,ok,sum⟩ : w≤min B n ∧ l≤w ∧ u.length=m ∧ (∀ v ∈ u,v≤B) ∧ u.sum=n-w :=
        bounds _ pm
      change w≤min B n at h; change l≤w at le; change u.length=m at len
      change u.sum=n-w at sum; change ∀ v ∈ u,v≤B at ok
      change (word (l::u) (w-l)).count true=m+1 ∧ (word (l::u) (w-l)).count false=n ∧ _
      obtain ⟨tc,fc⟩ := counts (l::u) (w-l); simp only [List.length_cons,List.sum_cons] at tc fc
      refine ⟨by omega,by omega,?_⟩
      change safe B (word (l::u) (w-l)); simp only [safe,invert]; exact ⟨by omega,ok⟩
    · rintro ⟨tc,fc,ok⟩; obtain ⟨u,r,e⟩ := (show ∃ u r,gaps s=(u,r) from ⟨_,_,Prod.eta _ |>.symm⟩)
      have eq := spell s; rw [e] at eq; cases u with
      | nil => simp [safe,e] at ok
      | cons l u => simp only [safe,e] at ok; have c := counts (l::u) r; rw [eq] at c
                    simp only [List.length_cons,List.sum_cons] at c
                    refine mem_image.mpr ⟨⟨l+r,l,u⟩,?_,?_⟩
                    · apply mem_sigma.mpr; refine ⟨mem_range.mpr (by dsimp; omega),?_⟩
                      exact mem_product.mpr ⟨mem_range.mpr (by dsimp; omega),mem_filter.mpr
                        ⟨(listing m u).2 ⟨by omega,ok.2⟩,by change u.sum=n-(l+r); omega⟩⟩
                    · simpa [make] using eq
  · rw [card_image_of_injOn,card_sigma]; swap
    · rintro ⟨w,l,u⟩ pm ⟨v,k,z⟩ qm eq
      have h : l≤w := (bounds _ pm).2.1; have g : k≤v := (bounds _ qm).2.1
      have e := congrArg gaps eq
      simp only [make,invert,Prod.mk.injEq,List.cons.injEq] at e
      obtain ⟨⟨rfl,rfl⟩,q⟩ := e; have same : w=v := by omega
      exact congrArg (fun j => (⟨j,(l,u)⟩ : (w : Nat) × (Nat × List Nat))) same
    · simp only [card_product,card_range]

end DryGaps
