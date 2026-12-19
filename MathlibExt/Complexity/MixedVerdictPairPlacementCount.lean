/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Mixed pairs in placements of a fixed binary pool -/

@[expose] public section
namespace PairPlacements
open Finset

/-- **A placement specifies the positive left slots and the positive right slots.**
The pair labels are fixed and the two slots are distinguishable. Repeated copies of the
same verdict are not assigned extra ticket identities.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, repetition and error reduction, pp. 121–123,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source discusses repeated binary
verdicts. Defined here. -/
abbrev Layout (m : Nat) := Finset (Fin m) × Finset (Fin m)

/-- **A mixed pair has exactly one positive slot.**
The orientation of its positive slot can vary independently at each mixed pair.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, repetition and error reduction, pp. 121–123,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text treats binary verdicts.
Defined here. -/
def mixed {m : Nat} (v : Layout m) := (v.1\v.2) ∪ (v.2\v.1)

/-- **With fixed mixed and all-positive counts the exact placement count has three factors.**
Choose $k$ mixed pairs, then choose their positive sides, then choose $a$ all-positive
pairs among the rest. The total number of positives is $k+2a$. Impossible parameters
have count zero, with one empty placement when all counts are zero.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, repetition and error reduction, pp. 121–123,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source motivates comparing binary
trials. Proved here. -/
theorem census (m k a : Nat) :
    let V := (univ : Finset (Layout m)).filter (fun v => (mixed v).card=k ∧ (v.1 ∩ v.2).card=a)
    V.card=m.choose k*2^k*(m-k).choose a ∧
    (∀ v ∈ V,v.1.card+v.2.card=k+2*a) ∧ (V.Nonempty ↔ k≤m ∧ a≤m-k) := by
  classical
  intro V
  let S := (univ : Finset (Fin m)).powersetCard k
  let choices (t : Finset (Fin m)) := t.powerset ×ˢ (tᶜ.powersetCard a)
  let T := S.sigma choices
  let enc (v : Layout m) : Sigma (fun _ : Finset (Fin m) => Layout m) :=
    ⟨mixed v,v.1\v.2,v.1 ∩ v.2⟩
  let dec (t : Sigma (fun _ : Finset (Fin m) => Layout m)) : Layout m :=
    (t.2.2 ∪ t.2.1,t.2.2 ∪ (t.1\t.2.1))
  have dis (v : Layout m) : Disjoint (v.1\v.2) (v.2\v.1) := by apply disjoint_left.mpr; simp; tauto
  have back (v : Layout m) : dec (enc v)=v := by ext i <;> simp [enc,dec,mixed]; tauto
  have forward (t) (h : t ∈ T) : enc (dec t)=t := by
    obtain ⟨s,⟨l,b⟩⟩ := t; obtain ⟨hs,pair⟩ := mem_sigma.mp h
    obtain ⟨sub,pb⟩ := mem_product.mp pair
    have sl := mem_powerset.mp sub; have sb := (mem_powersetCard.mp pb).1
    apply Sigma.ext
    · ext i; simp [enc,dec,mixed]; specialize @sl i; specialize @sb i; simp at *; tauto
    · apply heq_of_eq; ext i <;> simp [enc,dec] <;> specialize @sl i <;> specialize @sb i <;>
        simp at * <;> tauto
  have belongs (v : Layout m) : v ∈ V ↔ enc v ∈ T := by
    simp only [V,T,S,choices,enc,mem_filter,mem_univ,true_and,mem_sigma,mem_product,
      mem_powersetCard,subset_univ,mem_powerset]; constructor
    · rintro ⟨h,e⟩; refine ⟨h,?_,?_,e⟩
      · exact subset_union_left
      · intro i m; simp [mixed] at *; tauto
    · rintro ⟨h,_,_,e⟩; exact ⟨h,e⟩
  have eq : V.card=T.card := card_bij (fun v _ => enc v) (fun v h => (belongs v).1 h)
    (fun x _ y _ same => by simpa only [back] using congrArg dec same)
    (fun t h => ⟨dec t,(belongs _).2 (by rw [forward t h]; exact h),forward t h⟩)
  have count : V.card=m.choose k*2^k*(m-k).choose a := by
    rw [eq,card_sigma]; have term (t) (h : t ∈ S) : (choices t).card=2^k*(m-k).choose a := by
      have sz := (mem_powersetCard.mp h).2
      rw [show (choices t).card=t.powerset.card*(tᶜ.powersetCard a).card from card_product ..,
        card_powerset,card_powersetCard,card_compl,Fintype.card_fin,sz]
    rw [sum_congr rfl term]; simp [S,mul_assoc]
  refine ⟨count,?_,?_⟩
  · intro v h; obtain ⟨mix,both⟩ := (mem_filter.mp h).2
    rw [mixed,card_union_of_disjoint (dis _)] at mix
    have l := card_sdiff_add_card_inter v.1 v.2; have r := card_sdiff_add_card_inter v.2 v.1
    rw [inter_comm v.2 v.1,both] at r; omega
  · have pos (n j : Nat) : 0<n.choose j ↔ j≤n := by
      constructor
      · intro h; by_contra! bad; rw [Nat.choose_eq_zero_of_lt bad] at h; omega
      · exact Nat.choose_pos
    rw [←card_pos,count]; simpa using and_congr (pos m k) (pos (m-k) a)

/-- **A fixed positive-ticket total restricts the mixed count to a parity class in an interval.**
With $g$ positives among $2m$ slots, the number of mixed pairs cannot exceed either the
positive or the negative supply. All such counts of the same parity as $g$ occur.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.4.1, repetition and error reduction, pp. 121–123,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text discusses combining repeated
verdicts. Proved here. -/
theorem feasible (m g k : Nat) (room : g ≤ 2 * m) :
    (∃ v : Layout m, (mixed v).card=k ∧ v.1.card+v.2.card=g) ↔
      k≤g ∧ k≤2*m-g ∧ (g-k)%2=0 := by
  constructor
  · rintro ⟨v,h,count⟩; let a := (v.1 ∩ v.2).card
    let V := (univ : Finset (Layout m)).filter (fun z => (mixed z).card=k ∧ (z.1 ∩ z.2).card=a)
    have member : v ∈ V := mem_filter.mpr ⟨mem_univ _,h,rfl⟩
    have sz := (census m k a).2.1 v member
    have lim := (census m k a).2.2.mp ⟨v,member⟩; omega
  · rintro ⟨kg,kn,par⟩; let a := (g-k)/2
    have h : k≤m ∧ a≤m-k := by dsimp [a]; omega
    obtain ⟨v,mem⟩ := (census m k a).2.2.mpr h
    have sz := (census m k a).2.1 v mem
    exact ⟨v,(mem_filter.mp mem).2.1,by dsimp [a] at sz; omega⟩

end PairPlacements
