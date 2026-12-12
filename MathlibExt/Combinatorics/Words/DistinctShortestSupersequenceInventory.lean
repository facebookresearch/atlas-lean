/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Shortest common supersequences of two words, counted without embedding multiplicity -/

@[expose] public section
namespace ShortMerge
open Finset

/-- **A canonical candidate consumes at least one outstanding first symbol on each step.**
Matching first symbols are consumed simultaneously. Distinct first symbols lead to two
disjoint first-letter families. This finite inventory may contain nonminimal candidates.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
subsequences by preserving letter order. Defined here. -/
def candidates {A : Type*} [DecidableEq A] : List A → List A → Finset (List A)
  | [],y => {y} | a::x,[] => {a::x}
  | a::x,b::y => if a=b then (candidates x y).image (a::·) else
      (candidates x (b::y)).image (a::·) ∪ (candidates (a::x) y).image (b::·)
termination_by x y => x.length+y.length

/-- **The count at a fixed length branches only on first letters, not on deletion masks.**
The length budget is reduced at each emitted symbol. When one input is empty, only the
other remaining word belongs to the canonical inventory.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the two subsequence constraints. Defined here. -/
def count {A : Type*} [DecidableEq A] : Nat → List A → List A → Nat
  | k,[],y => if y.length=k then 1 else 0
  | k,_::x,[] => if x.length+1=k then 1 else 0
  | 0,_::_,_::_ => 0
  | k+1,a::x,b::y => if a=b then count k x y else count k x (b::y)+count k (a::x) y

/-- **The optimum length consumes the shared leading letter once, or takes the cheaper branch.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
subsequences. Defined here. -/
def optLen {A : Type*} [DecidableEq A] : List A → List A → Nat
  | [],y => y.length | _::x,[] => x.length+1
  | a::x,b::y => 1+if a=b then optLen x y else min (optLen x (b::y)) (optLen (a::x) y)
termination_by x y => x.length+y.length

/-- **The first nonzero inventory length is the true optimum and its count is exact.**
Every common superword contains a canonical candidate as a subsequence. Consequently
at the least candidate length the inventory contains every shortest spelling, exactly
once, regardless of the number of embeddings. Empty inputs and repeated letters are
allowed, and the alphabet need not be finite.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, pp. 6–7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source defines
word subsequences. Proved here. -/
theorem shortest {A : Type*} [DecidableEq A] (x y : List A) :
    let k := optLen x y
    IsLeast {n | ∃ w : List A,x.Sublist w ∧ y.Sublist w ∧ w.length=n} k ∧
      (∀ w,(w ∈ (candidates x y).filter (fun w => w.length=k)) ↔
        x.Sublist w ∧ y.Sublist w ∧ w.length=k) ∧
      ((candidates x y).filter (fun w => w.length=k)).card=count k x y ∧
      (∀ w : List A,x.Sublist w → y.Sublist w → ∃ v ∈ candidates x y,v.Sublist w) := by
  classical
  intro k
  have fit (u v : List A) : ∀ z ∈ candidates u v,u.Sublist z ∧ v.Sublist z := by
    induction u,v using candidates.induct with
    | case1 y => simp [candidates]
    | case2 a x => simp [candidates]
    | case3 x b y ih =>
      intro z m; simp only [candidates,ite_true,eq_self,mem_image] at m
      obtain ⟨w,ok,rfl⟩ := m; obtain ⟨l,r⟩ := ih w ok; exact ⟨l.cons_cons _,r.cons_cons _⟩
    | case4 a x b y ne il ir =>
      intro z m; simp only [candidates,ite_eq_right ne,mem_union,mem_image] at m
      rcases m with ⟨w,ok,rfl⟩|⟨w,ok,rfl⟩
      · obtain ⟨l,r⟩ := il w ok; exact ⟨l.cons_cons _,r.cons _⟩
      · obtain ⟨l,r⟩ := ir w ok; exact ⟨l.cons _,r.cons_cons _⟩
  have inside (w u v : List A) (us : u.Sublist w) (vs : v.Sublist w) :
      ∃ z ∈ candidates u v,z.Sublist w := by
    induction w generalizing u v with
    | nil => simp_all [candidates]
    | cons c w ih => cases u with
      | nil => exact ⟨_,by simp [candidates],vs⟩
      | cons a x => cases v with
        | nil => exact ⟨_,by simp [candidates],us⟩
        | cons b y =>
          have un {p : A} {z} (h : (p::z).Sublist (c::w)) (ne : p≠c) : (p::z).Sublist w := by
            rcases List.sublist_cons_iff.mp h with l|⟨r,eq,_⟩; · exact l
            exact (ne (List.cons.inj eq).1).elim
          by_cases ac : a=c
          · subst a; by_cases bc : b=c
            · subst b; obtain ⟨z,m,h⟩ := ih x y us.tail vs.tail
              exact ⟨_,by simp [candidates,m],h.cons_cons _⟩
            · obtain ⟨z,m,h⟩ := ih x (b::y) us.tail (un vs bc)
              exact ⟨_,by simp [candidates,Ne.symm bc,m],h.cons_cons _⟩
          · by_cases bc : b=c
            · subst b; obtain ⟨z,m,h⟩ := ih (a::x) y (un us ac) vs.tail
              exact ⟨_,by simp [candidates,ac,m],h.cons_cons _⟩
            · obtain ⟨z,m,h⟩ := ih _ _ (un us ac) (un vs bc); exact ⟨z,m,h.cons _⟩
  have tally (s t : List A) (k : Nat) : ((candidates s t).filter (fun z => z.length=k)).card=
      count k s t := by
    have singleton (u : List A) (j : Nat) : (({u} : Finset _).filter (fun z => z.length=j)).card=
        if u.length=j then 1 else 0 := by rw [filter_singleton]; split_ifs <;> simp
    induction k generalizing s t with
    | zero => cases s with
      | nil => rw [candidates,count,singleton]
      | cons a x => cases t with
        | nil => rw [candidates,count,singleton]; rfl
        | cons b y =>
          rw [count,card_eq_zero]; ext u; simp only [mem_filter,notMem_empty,iff_false]
          rintro ⟨m,len⟩; rw [candidates] at m; split at m <;> simp_all
    | succ k ih => cases s with
      | nil => rw [candidates,count,singleton]
      | cons a s => cases t with
        | nil => rw [candidates,count,singleton]; rfl
        | cons b t =>
          have row (u : Finset (List A)) (c : A) : (u.image (c::·)).filter (fun z => z.length=k+1)=
              (u.filter (fun z => z.length=k)).image (c::·) := by ext; simp; grind
          by_cases e : a=b
          · simp [candidates,count,e,row,ih,card_image_of_injective _ List.cons_injective]
          · rw [candidates,ite_eq_right e,filter_union,row,row,card_union_of_disjoint]
            · simp [count,e,ih,card_image_of_injective _ List.cons_injective]
            · apply disjoint_left.mpr; simp; grind
  have price (s t : List A) : (∃ p ∈ candidates s t,p.length=optLen s t) ∧
      ∀ z ∈ candidates s t,optLen s t≤z.length := by
    induction s,t using candidates.induct with
    | case1 y => simp [candidates,optLen]
    | case2 a x => simp [candidates,optLen]
    | case3 x a y ih =>
      obtain ⟨⟨p,m,e⟩,low⟩ := ih
      simp only [candidates,optLen,eq_self,ite_true,mem_image]
      refine ⟨⟨a::p,⟨p,m,rfl⟩,by simp [e,Nat.add_comm]⟩,?_⟩
      rintro _ ⟨z,zm,rfl⟩; have := low z zm; simp only [List.length_cons]; omega
    | case4 a x b y ne il ir =>
      obtain ⟨⟨p,pm,ep⟩,lp⟩ := il; obtain ⟨⟨q,qm,eq⟩,lq⟩ := ir
      simp only [candidates,optLen,ite_eq_right ne,mem_union,mem_image]; constructor
      · by_cases cheaper : p.length≤q.length
        · exact ⟨a::p,Or.inl ⟨p,pm,rfl⟩,by simp only [List.length_cons]; omega⟩
        · exact ⟨b::q,Or.inr ⟨q,qm,rfl⟩,by simp only [List.length_cons]; omega⟩
      · rintro _ (⟨z,zm,rfl⟩|⟨z,zm,rfl⟩)
        · have := lp z zm; simp only [List.length_cons]; omega
        · have := lq z zm; simp only [List.length_cons]; omega
  obtain ⟨⟨p,pm,psz⟩,lower⟩ := price x y
  have low (t) (tm : t ∈ candidates x y) : p.length≤t.length := psz ▸ lower _ tm
  have best (z : List A) (a : x.Sublist z) (b : y.Sublist z) : p.length≤z.length := by
    obtain ⟨t,m,h⟩ := inside _ _ _ a b; exact (low t m).trans h.length_le
  change p.length=k at psz; rw [←psz]
  refine ⟨⟨⟨p,(fit _ _ _ pm).1,(fit _ _ _ pm).2,rfl⟩,?_⟩,?_,tally ..,fun z => inside z x y⟩
  · rintro _ ⟨z,a,b,rfl⟩; exact best _ a b
  · intro z; simp only [mem_filter]; constructor
    · rintro ⟨m,eq⟩; exact ⟨(fit _ _ _ m).1,(fit _ _ _ m).2,eq⟩
    · rintro ⟨a,b,eq⟩; obtain ⟨t,m,h⟩ := inside _ _ _ a b
      have same := h.eq_of_length (Nat.le_antisymm h.length_le (eq ▸ low t m)); exact ⟨same ▸ m,eq⟩

end ShortMerge
