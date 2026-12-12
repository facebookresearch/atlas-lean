/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic

/-! # Pair counts supported by a variable gap price -/

@[expose] public section
namespace AlignBand
open Finset

/-- **An alignment discards positions or pairs the two next letters in order.**
The indices count paired positions and unequal pairs. Each unpaired position pays
its gap price even if it is consecutive to another unpaired position.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, aligned ordered subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
ordered word positions. The alignment model is local. Defined here. -/
inductive Align {A : Type*} [DecidableEq A] : List A → List A → Nat → Nat → Prop where
  | nil : Align [] [] 0 0
  | left {x y k c} (a) : Align x y k c → Align (a::x) y k c
  | right {x y k c} (b) : Align x y k c → Align x (b::y) k c
  | pair {x y k c} (a b) : Align x y k c → Align (a::x) (b::y) (k+1) (c+(if a=b then 0 else 1))

/-- **The spectrum records attainable pair-count and mismatch-count combinations.**
A score reached by multiple alignments is stored once; the two input orders are fixed.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, aligned ordered subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
alignment by order-preserving position choices. Defined here. -/
def spectrum {A : Type*} [DecidableEq A] : List A → List A → Finset (Nat × Nat)
  | [],_ => {(0,0)}
  | _::_,[] => {(0,0)}
  | a::x,b::y => spectrum x (b::y) ∪ spectrum (a::x) y ∪
      (spectrum x y).image (fun z => (z.1+1,z.2+(if a=b then 0 else 1)))
termination_by x y => x.length+y.length

/-- **A paired length is optimal on the intersection of explicit lower and upper gap-price bounds.**
At a fixed attainable pair count only the least mismatch count can be optimal. For
each smaller count the rival comparison imposes a lower bound on the price of an
unpaired position; each larger count gives an upper bound. Closed bounds retain ties.
Counts whose interval is empty are not optimal at any admissible price. Increasing
the price cannot decrease the chosen pair count between two distinct prices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, aligned ordered subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
finite words and subsequences. The parametric alignment law is local. Proved here. -/
theorem band {A : Type*} [DecidableEq A] (x y : List A) :
    let S := spectrum x y
    let row := fun k => (S.filter (fun z => z.1=k)).image Prod.snd
    let price := fun (g : Rat) (k c : Nat) => c+g*((x.length:Rat)+y.length-2*k)
    let wins := fun g k c => Align x y k c ∧ ∀ j a,Align x y j a → price g k c ≤ price g j a
    (∀ k c,(k,c) ∈ S ↔ Align x y k c) ∧
    (∀ k c (g : Rat),0 ≤ g → (wins g k c ↔ c ∈ row k ∧
      (∀ a ∈ row k,c ≤ a) ∧
      (∀ j < k,∀ a ∈ row j,(c:Rat)-a ≤ g*(2*((k:Rat)-j))) ∧
      ∀ j,k < j → ∀ a ∈ row j,g*(2*((j:Rat)-k))≤(a:Rat)-c)) ∧
    ∀ g h k c j a,0 ≤ g → g < h → wins g k c → wins h j a → k ≤ j := by
  intro S row price wins
  have nilL {v : List A} {k c} (h : Align [] v k c) : k=0 ∧ c=0 := by
    generalize e : ([] : List A)=u at h; induction h <;> simp_all
  have nilR {u : List A} {k c} (h : Align u [] k c) : k=0 ∧ c=0 := by
    generalize e : ([] : List A)=v at h; induction h <;> simp_all
  have empty (u v : List A) : Align u v 0 0 := by
    induction u with | cons a u ih => exact .left a ih | nil =>
      induction v with | nil => exact .nil | cons b v ih => exact .right b ih
  have ok (u v : List A) (k c) : (k,c) ∈ spectrum u v ↔ Align u v k c := by
    induction u,v using spectrum.induct generalizing k c with
    | case1 v =>
      rw [spectrum]; simp only [mem_singleton,Prod.mk.injEq]; constructor
      · rintro ⟨rfl,rfl⟩; exact empty [] v
      · exact nilL
    | case2 a u =>
      rw [spectrum]; simp only [mem_singleton,Prod.mk.injEq]; constructor
      · rintro ⟨rfl,rfl⟩; exact empty (a::u) []
      · exact nilR
    | case3 a u b v iu iv iuv =>
      rw [spectrum]; simp only [mem_union,mem_image,Prod.exists,Prod.mk.injEq,iu,iv,iuv]
      constructor
      · rintro ((l|r)|⟨k,c,h,eq,e⟩); · exact .left a l
        · exact .right b r
        · exact eq ▸ e ▸ Align.pair a b h
      · intro h; cases h with
        | left _ t => exact Or.inl (Or.inl t)
        | right _ t => exact Or.inl (Or.inr t)
        | pair a b t => exact Or.inr ⟨_,_,t,rfl,rfl⟩
  have rm (k c) : c ∈ row k ↔ Align x y k c := by
    simp only [row,mem_image,mem_filter,Prod.exists]; constructor
    · rintro ⟨u,v,⟨m,rfl⟩,rfl⟩; exact (ok ..).1 m
    · intro e; exact ⟨k,c,⟨(ok ..).2 e,rfl⟩,rfl⟩
  refine ⟨ok x y,?_,?_⟩
  · intro k c g _; constructor
    · rintro ⟨fit,least⟩; refine ⟨(rm ..).2 fit,?_,?_,?_⟩
      · intro a am; have h := least k a ((rm ..).1 am); dsimp [price] at h
        exact_mod_cast (by linarith : (c:Rat) ≤ a)
      · intro j _ a am; have h := least j a ((rm ..).1 am); dsimp [price] at h; linarith only [h]
      · intro j _ a am; have h := least j a ((rm ..).1 am); dsimp [price] at h; linarith only [h]
    · rintro ⟨cm,low,before,after⟩; refine ⟨(rm ..).1 cm,?_⟩; intro j a am; dsimp [price]
      rcases lt_trichotomy j k with lt|rfl|gt
      · have h := before j lt a ((rm ..).2 am); linarith only [h]
      · have h := low a ((rm ..).2 am)
        exact_mod_cast (add_le_add_left (show (c:Rat) ≤ a by exact_mod_cast h) _)
      · have h := after j gt a ((rm ..).2 am); linarith only [h]
  · intro g h k c j a _ lt G H; by_contra! rev
    have u := G.2 j a H.1; have v := H.2 k c G.1; dsimp [price] at u v
    have pos : 0 < (h-g)*((k:Rat)-j) :=
      mul_pos (sub_pos.mpr lt) (sub_pos.mpr (by exact_mod_cast rev))
    linarith only [pos,u,v]

end AlignBand
