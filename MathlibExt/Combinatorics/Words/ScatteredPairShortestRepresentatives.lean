/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Shortest representatives of a scattered pair profile -/

@[expose] public section
namespace PairShadow
open Finset

/-- **An ordered pair is observed if its two letters occur at strictly increasing positions.**
When `<` is irreflexive, as for the finite linear orders in `shortest`, a repeated-letter pair
therefore needs two distinct occurrences. Positions form a finite linear order in the
compression theorem.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered subsequences. Defined here. -/
def Seen {A I : Type*} [LT I] (x : I → A) (a b : A) := ∃ i j,i < j ∧ x i=a ∧ x j=b

/-- **Two words share a profile if both singleton support and ordered pair support agree.**
Neither multiplicities of pairs nor adjacency of their positions are observed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
subsequence positions. The support observation is local. Defined here. -/
def Same {A I J : Type*} [LT I] [LT J] (x : I → A) (y : J → A) :=
  (∀ a,(∃ i,x i=a) ↔ ∃ j,y j=a) ∧ ∀ a b,Seen x a b ↔ Seen y a b

open scoped Classical in
/-- **First and last occurrences give a shortest subword with the same pair profile.**
One position is mandatory for each present letter, with one more for each letter
forming a repeated-letter pair. Equality in the length bound forces every letter to
use exactly that minimum multiplicity. For two present letters the pair is present
exactly when the first position of the first precedes the last position of the second;
these endpoint inequalities complete the test for alternative shortest representatives.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, indices and subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
indexed subsequences. The shortest-representative law is local. Proved here. -/
theorem shortest {A I : Type*} [Fintype A] [DecidableEq A] [Fintype I] [LinearOrder I]
    (x : I → A) :
    let row := fun a => univ.filter (fun i => x i=a)
    let ends := univ.filter (fun i => (∀ j,x j=x i → i ≤ j) ∨ (∀ j,x j=x i → j ≤ i))
    let need := fun a => if Seen x a a then 2 else if (row a).Nonempty then 1 else 0
    Same x (fun i : ends => x i) ∧ ends.card=∑ a,need a ∧
    (∀ a b (h : (row a).Nonempty) (k : (row b).Nonempty),
      Seen x a b ↔ (row a).min' h < (row b).max' k) ∧
    ∀ {J : Type} [Fintype J] [LinearOrder J] (y : J → A),Same x y →
      ends.card ≤ Fintype.card J ∧ (Fintype.card J=ends.card ↔
        ∀ a,(univ.filter (fun j => y j=a)).card=need a) := by
  classical
  intro row ends need
  have mem (i a) : i ∈ row a ↔ x i=a := by simp [row]
  have first (a) (h : (row a).Nonempty) : (row a).min' h ∈ ends := by
    let m := (row a).min' h; have e : x m=a := (mem ..).1 (min'_mem ..)
    exact mem_filter.mpr ⟨mem_univ _,Or.inl (fun j eq => min'_le _ _ ((mem ..).2 (eq.trans e)))⟩
  have last (a) (h : (row a).Nonempty) : (row a).max' h ∈ ends := by
    let m := (row a).max' h; have e : x m=a := (mem ..).1 (max'_mem ..)
    exact mem_filter.mpr ⟨mem_univ _,Or.inr (fun j eq => le_max' _ _ ((mem ..).2 (eq.trans e)))⟩
  have pair (a b) (h : (row a).Nonempty) (k : (row b).Nonempty) :
      Seen x a b ↔ (row a).min' h < (row b).max' k := by
    constructor
    · rintro ⟨i,j,lt,e,d⟩; exact lt_of_le_of_lt (min'_le _ _ ((mem ..).2 e))
        (lt_of_lt_of_le lt (le_max' _ _ ((mem ..).2 d)))
    · intro lt; exact ⟨_,_,lt,(mem ..).1 (min'_mem ..),(mem ..).1 (max'_mem ..)⟩
  have same : Same x (fun i : ends => x i) := by
    constructor
    · intro a; constructor
      · rintro ⟨i,e⟩; let h : (row a).Nonempty := ⟨i,(mem ..).2 e⟩
        exact ⟨⟨_,first a h⟩,(mem ..).1 (min'_mem _ h)⟩
      · rintro ⟨j,e⟩; exact ⟨j.val,e⟩
    · intro a b; constructor
      · intro obs; obtain ⟨i,j,lt,ei,ej⟩ := obs
        let h : (row a).Nonempty := ⟨i,(mem ..).2 ei⟩; let k : (row b).Nonempty := ⟨j,(mem ..).2 ej⟩
        exact ⟨⟨_,first a h⟩,⟨_,last b k⟩,(pair a b h k).1 ⟨i,j,lt,ei,ej⟩,
          (mem ..).1 (min'_mem _ h),(mem ..).1 (max'_mem _ k)⟩
      · rintro ⟨i,j,lt,e,d⟩; exact ⟨i.val,j.val,lt,e,d⟩
  have bill (a) : (ends.filter (fun i => x i=a)).card=need a := by
    by_cases h : (row a).Nonempty
    · let l := (row a).min' h; let r := (row a).max' h
      have lm : l ∈ row a := min'_mem ..; have rm : r ∈ row a := max'_mem ..
      have eq : ends.filter (fun i => x i=a)={l,r} := by
        ext i; constructor
        · intro im; obtain ⟨en,e⟩ := mem_filter.mp im; have m := (mem ..).2 e
          rcases (mem_filter.mp en).2 with left|right
          · have le := left l (((mem ..).1 lm).trans e.symm)
            exact mem_insert.mpr (Or.inl (le_antisymm le (min'_le _ _ m)))
          · have le := right r (((mem ..).1 rm).trans e.symm)
            exact mem_insert.mpr (Or.inr (mem_singleton.mpr (le_antisymm (le_max' _ _ m) le)))
        · intro im; rcases mem_insert.mp im with rfl|im
          · exact mem_filter.mpr ⟨first a h,(mem ..).1 lm⟩
          · obtain rfl := mem_singleton.mp im; exact mem_filter.mpr ⟨last a h,(mem ..).1 rm⟩
      rw [eq]; have ord : l ≤ r := min'_le _ _ rm
      have p := pair a a h h; change Seen x a a ↔ l < r at p
      by_cases e : l=r
      · have no : ¬Seen x a a := by rw [p,e]; exact lt_irrefl _
        simp [need,no,h,e]
      · have yes := p.mpr (lt_of_le_of_ne ord e); simp [need,yes,e]
    · have none : ∀ i,x i≠a := fun i e => h ⟨i,(mem ..).2 e⟩
      have no : ¬Seen x a a := by rintro ⟨i,_,_,e,_⟩; exact none i e
      simp [need,h,no,none]
  have sz : ends.card=∑ a,need a := by
    rw [card_eq_sum_card_fiberwise (s:=ends) (t:=univ) (f:=x) (fun _ _ => mem_univ _)]
    exact sum_congr rfl (fun a _ => bill a)
  refine ⟨same,sz,pair,?_⟩; intro J _ _ y sy
  let mass (a : A) := (univ.filter (fun j => y j=a)).card
  have enough (a) : need a ≤ mass a := by
    dsimp only [need]; split_ifs with rep has
    · obtain ⟨i,j,lt,ei,ej⟩ := (sy.2 a a).1 rep; let F := univ.filter (fun k => y k=a)
      have sub : {i,j} ⊆ F := insert_subset (mem_filter.mpr ⟨mem_univ _,ei⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_univ _,ej⟩))
      have b := card_le_card sub; simpa [lt.ne,mass,F] using b
    · obtain ⟨i,m⟩ := has; obtain ⟨j,e⟩ := (sy.1 a).1 ⟨i,(mem ..).1 m⟩
      exact card_pos.mpr ⟨j,by simp [e]⟩
    · exact Nat.zero_le _
  have total : Fintype.card J=∑ a,mass a := by
    simpa [mass] using
      (card_eq_sum_card_fiberwise (s:=univ) (t:=univ) (f:=y) (fun _ _ => mem_univ _))
  rw [sz,total]; refine ⟨sum_le_sum (fun a _ => enough a),?_⟩
  constructor
  · intro eq a; by_contra ne; have lt := lt_of_le_of_ne (enough a) (Ne.symm ne)
    have bad := sum_lt_sum (s:=univ) (fun i _ => enough i) ⟨a,mem_univ _,lt⟩; omega
  · intro all'; exact sum_congr rfl (fun a _ => all' a)

end PairShadow
