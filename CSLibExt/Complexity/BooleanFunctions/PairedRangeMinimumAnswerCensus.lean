/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Cross-tabulation of two range-minimum answer tables -/

@[expose] public section
namespace RangeAnswers
open Finset

/-- **A range winner is the first occurrence of its minimum in the half-open interval.**
A tied position on the left blocks the candidate, but a tie on the right does not.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives binary observations.
The range query is local. Defined here. -/
abbrev Wins {A : Type*} [LinearOrder A] (a : Nat → A) (i : Nat) (e : Nat × Nat) :=
  e.1 ≤ i ∧ i < e.2 ∧ (∀ k ∈ Ico e.1 i,a i < a k) ∧ ∀ k ∈ Ioo i e.2,a i ≤ a k

/-- **The left boundary lies immediately after the last earlier key no larger than the candidate.**
It is zero when there is no earlier blocker.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the query model.
Defined here. -/
def lo {A : Type*} [LinearOrder A] (a : Nat → A) (i : Nat) :=
  ((range i).filter (fun k => a k ≤ a i)).sup (·+1)

/-- **The right boundary is the next strictly smaller key, or the array length.**
An exclusive range end may equal the blocking position.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies the query model.
Defined here. -/
def hi {A : Type*} [LinearOrder A] (a : Nat → A) (n i : Nat) :=
  (insert n ((Ioo i n).filter (fun k => a k < a i))).min' (insert_nonempty ..)

private theorem hiN {T : Type*} [LinearOrder T] (f : Nat → T) (n i : Nat) : hi f n i ≤ n :=
  Finset.min'_le _ n (mem_insert_self n _)

private theorem bounds {T : Type*} [LinearOrder T] (f : Nat → T) {i l r} {n} (valid : r ≤ n) :
      Wins f i (l,r) ↔ lo f i ≤ l ∧ l ≤ i ∧ i < r ∧ r ≤ hi f n i := by
    have left' : lo f i ≤ l ↔ ∀ k ∈ Ico l i,f i<f k := by simp [lo]; grind
    have right' : r ≤ hi f n i ↔ ∀ k ∈ Ioo i r,f i ≤ f k := by
      simp only [hi,le_min'_iff,mem_insert,mem_filter,mem_Ioo]; grind
    rw [left',right']; dsimp [Wins]; tauto

/-- **The joint count for two specified winners is a product of two endpoint counts.**
Two arrays of the same length may have different key types and may contain ties.
For a prescribed pair of indices, left endpoints range from the later left blocker
boundary through the earlier winner. Right endpoints range strictly above the later
winner through the earlier right boundary. Truncated subtraction makes incompatible
pairs count zero. Summing the diagonal entries counts all intervals with a shared
answer; subtracting this number gives the disagreement count.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 11, binary queries, pp. 211–212,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source supplies binary queries.
Proved here. -/
theorem joint {A B : Type*} [LinearOrder A] [LinearOrder B] (a : Nat → A) (b : Nat → B) (n : Nat) :
    let E := ((range (n+1)) ×ˢ (range (n+1))).filter (fun e => e.1 < e.2)
    let cell := fun (i j : Nat) => E.filter (fun e => Wins a i e ∧ Wins b j e)
    let value := fun i j => (min i j+1-max (lo a i) (lo b j))*
      (min (hi a n i) (hi b n j)-max i j)
    (∀ i < n,∀ j < n,(cell i j).card=value i j) ∧
      (E.filter (fun e => ¬∃ i ∈ range n,Wins a i e ∧ Wins b i e)).card=
        E.card-∑ i ∈ range n,value i i := by
  classical
  intro E cell value
  have count (i j) (x : i < n) (y : j < n) : (cell i j).card=value i j := by
    let L : Nat := max (lo a i) (lo b j); let R : Nat := min (hi a n i) (hi b n j)
    have er : R ≤ n := le_trans (min_le_left _ _) (hiN a n i)
    have eq : cell i j=Icc L (min i j) ×ˢ Ioc (max i j) R := by
      ext ⟨l,r⟩; simp only [cell,E,mem_filter,mem_product,mem_range,mem_Icc,mem_Ioc]
      by_cases le : r ≤ n
      · rw [bounds a le,bounds b le]; dsimp [L,R]; omega
      · dsimp [L,R] at er ⊢; omega
    rw [eq,card_product,Nat.card_Icc,Nat.card_Ioc]
  have one (i j : Nat) (e : Nat × Nat) (h : Wins a i e) (g : Wins a j e) : i=j := by
    rcases lt_trichotomy i j with lt|eq|gt
    · have x := g.2.2.1 i (mem_Ico.mpr ⟨h.1,lt⟩);
      have y := h.2.2.2 j (mem_Ioo.mpr ⟨lt,g.2.1⟩); order
    · exact eq
    · have x := h.2.2.1 j (mem_Ico.mpr ⟨g.1,gt⟩);
      have y := g.2.2.2 i (mem_Ioo.mpr ⟨gt,h.2.1⟩); order
  let D := (range n).biUnion (fun i => cell i i)
  have eq : E.filter (fun e => ¬∃ i ∈ range n,Wins a i e ∧ Wins b i e)=E \ D := by
    ext e; constructor
    · intro m; obtain ⟨em,no⟩ := mem_filter.mp m; apply mem_sdiff.mpr; refine ⟨em,?_⟩
      intro dm; obtain ⟨i,im,v⟩ := mem_biUnion.mp dm; exact no ⟨i,im,(mem_filter.mp v).2⟩
    · intro d; obtain ⟨em,no⟩ := mem_sdiff.mp d; apply mem_filter.mpr; refine ⟨em,?_⟩
      rintro ⟨i,im,v⟩; exact no (mem_biUnion.mpr ⟨i,im,mem_filter.mpr ⟨em,v⟩⟩)
  have sub : D ⊆ E := by intro e em; obtain ⟨i,_,h⟩ := mem_biUnion.mp em; exact (mem_filter.mp h).1
  have size : D.card=∑ i ∈ range n,value i i := by
    dsimp only [D]; rw [card_biUnion]
    · exact sum_congr rfl (fun i im => count i i (mem_range.mp im) (mem_range.mp im))
    intro i _ j _ ne; apply disjoint_left.mpr; intro e v w
    exact ne (one i j e (mem_filter.mp v).2.1 (mem_filter.mp w).2.1)
  exact ⟨fun i x j y => count i j x y,by rw [eq,card_sdiff_of_subset sub,size]⟩

end RangeAnswers
