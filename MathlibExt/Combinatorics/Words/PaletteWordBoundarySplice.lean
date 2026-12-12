/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! # Letter inventories for equality-constrained templates and their seam -/

@[expose] public section
namespace PaletteSplice
open Finset

/-- **A nonempty template specifies a palette at each position and a bit at each inner boundary.**
A true bit requires adjacent letters to agree; false requires them to differ. Palettes
are sets rather than lists of options carrying multiplicities.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
finite words and their positions. Defined here. -/
inductive Tpl (A : Type*) where
  | one (S : Finset A) | more (S : Finset A) (equal : Bool) (tail : Tpl A)

/-- **The row words are the distinct suffixes following one specified first letter.**
The first letter is implicit in the index; every member spells one full word when that
letter is prepended. All rows of one template have the same word length.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.2, length and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text defines
word concatenation. Defined here. -/
def row {A : Type*} [DecidableEq A] [Fintype A] : Tpl A → A → Finset (List A)
  | .one S,a => if a ∈ S then {[]} else ∅
  | .more S e t,a => if a ∈ S then univ.biUnion (fun b =>
      if decide (a=b)=e then (row t b).image (b::·) else ∅) else ∅

/-- **The first-letter count uses either the same-letter row or all other rows.**
An excluded first letter has no completions. An empty palette can make all counts zero.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the position model. Defined here. -/
def count {A : Type*} [DecidableEq A] [Fintype A] : Tpl A → A → Nat
  | .one S,a => if a ∈ S then 1 else 0
  | .more S e t,a => if a ∈ S then
      if e then count t a else (∑ b,count t b)-count t a else 0

/-- **The tail length is fixed by the number of internal template boundaries.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.2, length and concatenation, p. 2,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
word length. Defined here. -/
def len {A : Type*} : Tpl A → Nat | .one _ => 0 | .more _ _ u => len u+1

/-- **The seam census counts literal concatenations with an equal or changing boundary.**
The left template is supplied in reverse order, starting at the seam, and the right one
in forward order. Thus both endpoints are indexed by first-letter rows. Splits at this
fixed seam are unique; different accepted pairs do not become the same concatenated word.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, substrings and positions, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
substrings and their order. Proved here. -/
theorem census {A : Type*} [DecidableEq A] [Fintype A] (L R : Tpl A) :
    let full := fun (t : Tpl A) => (univ : Finset A).biUnion (fun a => (row t a).image (a::·))
    let pairs := full L ×ˢ full R
    let eq := pairs.filter (fun p => p.1.head?=p.2.head?)
    let ne := pairs.filter (fun p => p.1.head?≠p.2.head?)
    let join := fun (p : List A × List A) => p.1.reverse++p.2
    (∀ (t : Tpl A) a,(row t a).card=count t a) ∧ Set.InjOn join ↑pairs ∧
    (eq.image join).card=(∑ a,count L a*count R a) ∧
    (ne.image join).card+(eq.image join).card=(∑ a,count L a)*(∑ a,count R a) := by
  classical
  intro full pairs eq ne join
  have separ {a b : A} (h : a≠b) (s t : Finset (List A)) :
      Disjoint (s.image (a::·)) (t.image (b::·)) := by
    apply disjoint_left.mpr; simp; grind
  have tally (t : Tpl A) (a) : (row t a).card=count t a := by
    induction t generalizing a with
    | one S => by_cases h : a ∈ S <;> simp [row,count,h]
    | more S e t ih =>
      by_cases h : a ∈ S; swap; · simp [row,count,h]
      simp only [row,count,ite_eq_left h]; rw [card_biUnion]; swap
      · intro b _ c _ diff; dsimp only [Function.onFun]
        split_ifs <;> simp_all
      have term (b) : (if decide (a=b)=e then (row t b).image (b::·) else ∅).card=
          if decide (a=b)=e then count t b else 0 := by
        split_ifs <;> simp [ih,card_image_of_injective _ List.cons_injective]
      simp only [term]; cases e
      · have part := sum_erase_add univ (count t) (mem_univ a)
        rw [←sum_filter]
        have filt : univ.filter (fun b => decide (a=b)=false)=univ.erase a := by ext; simp [ne_comm]
        rw [filt]; simp only [Bool.false_eq_true,ite_false]; omega
      · simp
  let layer (t : Tpl A) (a : A) := (row t a).image (a::·)
  have right (t : Tpl A) (a) : (layer t a).card=count t a := by
    simp [layer,tally,card_image_of_injective _ List.cons_injective]
  have total (t : Tpl A) : (full t).card=∑ a,count t a := by
    change (univ.biUnion (layer t)).card=_
    have dj : (↑(univ : Finset A) : Set A).PairwiseDisjoint (layer t) :=
      fun a _ b _ n => separ n (row t a) (row t b)
    rw [card_biUnion dj]; exact sum_congr rfl (fun a _ => right t a)
  have size (t : Tpl A) (a) (s) (m : s ∈ row t a) : s.length=len t := by
    induction t generalizing a s with
    | one S => unfold row at m; split at m <;> simp_all [len]
    | more S e t ih =>
      unfold row at m; split at m; swap; · simp at m
      obtain ⟨b,_,mb⟩ := mem_biUnion.mp m; split at mb; swap; · simp at mb
      obtain ⟨u,z,rfl⟩ := mem_image.mp mb; simp [len,ih _ _ z]
  have length (t : Tpl A) (s) (m : s ∈ full t) : s.length=len t+1 := by
    obtain ⟨a,_,z⟩ := mem_biUnion.mp m; obtain ⟨u,h,rfl⟩ := mem_image.mp z; simp [size _ _ _ h]
  have inj : Set.InjOn join ↑pairs := by
    rintro ⟨a,b⟩ ab ⟨c,d⟩ cd h; have la := length L a (mem_product.mp ab).1
    have lc := length L c (mem_product.mp cd).1
    change a.reverse++b=c.reverse++d at h
    have e := List.append_inj h (by simp [la,lc]); simpa using e
  have partition : eq=univ.biUnion (fun a => layer L a ×ˢ layer R a) := by
    ext z; simp only [eq,pairs,full,layer,mem_filter,mem_product,mem_biUnion,mem_image,mem_univ,
      true_and]; constructor <;> grind
  have dis : (↑(univ : Finset A) : Set A).PairwiseDisjoint (fun a => layer L a ×ˢ layer R a) := by
    intro a _ b _ h; apply disjoint_left.mpr; intro z za zb
    exact disjoint_left.mp (separ h (row L a) (row L b)) (mem_product.mp za).1 (mem_product.mp zb).1
  have qe : eq.card=∑ a,count L a*count R a := by rw [partition,card_biUnion dis]; simp [right]
  have all : ne.card+eq.card=pairs.card := by
    rw [←card_union_of_disjoint (by apply disjoint_left.mpr; simp [eq,ne]; grind)]; congr 1
    ext z; simp [eq,ne]; tauto
  refine ⟨tally,inj,?_,?_⟩
  · rw [card_image_iff.mpr (inj.mono (filter_subset ..)),qe]
  · rw [card_image_iff.mpr (inj.mono (filter_subset ..)),
      card_image_iff.mpr (inj.mono (filter_subset ..)),all]
    exact (card_product ..).trans (by rw [total,total])

end PaletteSplice
