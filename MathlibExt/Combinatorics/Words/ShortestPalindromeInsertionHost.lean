/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Palindrome
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Dual optimum insertion and deletion costs for palindromes -/

@[expose] public section
namespace PalInsert
open Finset

/-- **An outer-pair plan matches two supplied ends or supplies a missing partner by insertion.**
The three words are the input, its retained palindromic subsequence and its palindrome
host. The left and right insertion cases each consume just one input occurrence.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
order-preserving subsequences. Defined here. -/
inductive Plan {A : Type*} : List A → List A → List A → Prop where
  | nil : Plan [] [] []
  | single (a : A) : Plan [a] [a] [a]
  | pair {w c h} (a : A) : Plan w c h → Plan (a::(w++[a])) (a::(c++[a])) (a::(h++[a]))
  | left {w c h} (a : A) : Plan w c h → Plan (a::w) c (a::(h++[a]))
  | right {w c h} (a : A) : Plan w c h → Plan (w++[a]) c (a::(h++[a]))

private theorem sound {A : Type*} {u c h : List A} (p : Plan u c h) :
    c.Palindrome ∧ c.Sublist u ∧ h.Palindrome ∧
    u.Sublist h ∧ h.length+c.length=2*u.length := by
  induction p with
  | nil => exact ⟨.nil,.slnil,.nil,.slnil,rfl⟩
  | single a => exact ⟨.singleton _,List.Sublist.refl _,.singleton _,List.Sublist.refl _,rfl⟩
  | pair a _ ih => obtain ⟨cp,cs,hp,hs,len⟩ := ih
                   exact ⟨.cons_concat _ cp,(cs.append_right [a]).cons_cons _,.cons_concat _ hp,
                     (hs.append_right [a]).cons_cons _,by simp; omega⟩
  | left a _ ih => obtain ⟨cp,cs,hp,hs,len⟩ := ih
                   exact ⟨cp,cs.cons _,.cons_concat _ hp,
                     (List.sublist_append_of_sublist_left hs).cons_cons _,by simp; omega⟩
  | right a _ ih => obtain ⟨cp,cs,hp,hs,len⟩ := ih
                    exact ⟨cp,List.sublist_append_of_sublist_left cs,.cons_concat _ hp,
                      (hs.append_right [a]).cons _,by simp; omega⟩

/-- **A shortest palindrome host and a longest palindrome subsequence share an outer-pair plan.**
Insertions may occur anywhere in the word. If its length is $n$ and the longest retained
palindrome has length $k$, the minimum host length is $2n-k$: the insertion count is the
same as the fewest deletions to reach a palindrome. The extremizers are actual words,
including in the empty and singleton cases.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies word subsequences. Proved here. -/
theorem dual {A : Type*} (w : List A) :
    ∃ c h : List A,Plan w c h ∧ c.Palindrome ∧ c.Sublist w ∧ h.Palindrome ∧ w.Sublist h ∧
      h.length+c.length=2*w.length ∧ (∀ v : List A,v.Palindrome → v.Sublist w → v.length≤c.length) ∧
      (∀ z : List A,z.Palindrome → w.Sublist z → h.length≤z.length) := by
  classical
  have padL {u c h : List A} (p : Plan u c h) (l : List A) : ∃ z,Plan (l++u) c z := by
    induction l with
    | nil => exact ⟨h,p⟩
    | cons a l ih => obtain ⟨z,hz⟩ := ih; exact ⟨_,.left a hz⟩
  have padR {u c h : List A} (p : Plan u c h) (r : List A) : ∃ z,Plan (u++r) c z := by
    induction r using List.reverseRecOn with
    | nil => exact ⟨h,by simpa using p⟩
    | append_singleton r a ih => obtain ⟨z,hz⟩ := ih; exact ⟨_,by simpa using Plan.right a hz⟩
  have lift {c : List A} (pal : c.Palindrome) (u : List A) (sub : c.Sublist u) :
      ∃ h,Plan u c h := by
    induction pal generalizing u with
    | nil => obtain ⟨z,hz⟩ := padL (.nil : Plan ([] : List A) [] []) u; exact ⟨z,by simpa using hz⟩
    | singleton a => obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp (List.singleton_sublist.mp sub)
                     obtain ⟨z,hz⟩ := padL (Plan.single a) l; obtain ⟨v,hv⟩ := padR hz r
                     exact ⟨v,by simpa [eq,List.append_assoc] using hv⟩
    | @cons_concat a mid _ ih =>
      obtain ⟨L,V,e,am,tail⟩ := List.cons_sublist_iff.mp sub
      obtain ⟨l,l',lEq⟩ := List.mem_iff_append.mp am
      obtain ⟨M,R,vEq,ms,ar⟩ := List.append_sublist_iff.mp tail
      obtain ⟨r',r,rEq⟩ := List.mem_iff_append.mp (List.singleton_sublist.mp ar)
      obtain ⟨z,hz⟩ := ih M ms; obtain ⟨z1,h1⟩ := padL hz l'; obtain ⟨z2,h2⟩ := padR h1 r'
      obtain ⟨z3,h3⟩ := padL (Plan.pair a h2) l; obtain ⟨z4,h4⟩ := padR h3 r
      exact ⟨z4,by simpa [e,lEq,vEq,rEq,List.append_assoc] using h4⟩
  have extract {z : List A} (pal : z.Palindrome) (u : List A) (sub : u.Sublist z) :
      ∃ c : List A,c.Palindrome ∧ c.Sublist u ∧ 2*u.length≤z.length+c.length := by
    induction pal generalizing u with
    | nil => have eq := List.sublist_nil.mp sub; subst u; exact ⟨[],.nil,.slnil,by simp⟩
    | singleton a => rcases List.sublist_singleton.mp sub with rfl|rfl
                     · exact ⟨[],.nil,.slnil,by simp⟩
                     · exact ⟨[a],.singleton _,List.Sublist.refl _,by simp⟩
    | @cons_concat a z _ ih =>
      rcases List.sublist_cons_iff.mp sub with omitL|⟨v,rfl,withL⟩
      · obtain ⟨v,r,rfl,s1,s2⟩ := List.sublist_append_iff.mp omitL
        obtain ⟨c,cp,cs,bd⟩ := ih v s1; have cap := s2.length_le
        exact ⟨c,cp,List.sublist_append_of_sublist_left cs,by simp at *; omega⟩
      · obtain ⟨v,r,rfl,s1,s2⟩ := List.sublist_append_iff.mp withL
        obtain ⟨c,cp,cs,bd⟩ := ih v s1; rcases List.sublist_singleton.mp s2 with rfl|rfl
        · exact ⟨c,cp,by simpa using cs.cons a,by simp; omega⟩
        · exact ⟨a::(c++[a]),.cons_concat _ cp,(cs.append_right [a]).cons_cons _,by simp; omega⟩
  let C := w.sublists.toFinset.filter List.Palindrome
  have contains (v) : v ∈ C ↔ v.Sublist w ∧ v.Palindrome := by simp [C]
  obtain ⟨c,cm,hi⟩ := exists_max_image C List.length ⟨[],(contains _).2 ⟨List.nil_sublist _,.nil⟩⟩
  obtain ⟨cs,cp⟩ := (contains c).1 cm; obtain ⟨h,pl⟩ := lift cp w cs
  obtain ⟨pc,sc,ph,sh,sz⟩ := sound pl
  refine ⟨c,h,pl,pc,sc,ph,sh,sz,fun v vp vs => hi v ((contains _).2 ⟨vs,vp⟩),?_⟩
  intro z zp zs; obtain ⟨v,vp,vs,bd⟩ := extract zp w zs
  have cap := hi v ((contains _).2 ⟨vs,vp⟩); omega

/-- **A length-budget test for a palindrome host reduces to shorter input words.**
An empty input needs no space and a singleton needs one position. Otherwise the host
uses two positions for an outer pair. The input supplies its left end, its right end,
or both when they agree, and the remaining input must fit the residual budget. The
alternatives need not be disjoint; this is a feasibility recurrence, not a count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
§1.5, subsequences, p. 7,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture defines
word subsequences. Proved here. -/
theorem step {A : Type*} (w : List A) (B : Nat) :
    let fit := fun (v : List A) (n : Nat) => ∃ h : List A,h.Palindrome ∧ v.Sublist h ∧ h.length≤n
    fit w B ↔ w=[] ∨ (∃ a,w=[a] ∧ 1≤B) ∨ 2≤B ∧ ∃ a v,fit v (B-2) ∧
      (w=a::v ∨ w=v++[a] ∨ w=a::(v++[a])) := by
  intro fit; constructor
  · rintro ⟨z,zp,zs,b⟩; obtain ⟨c,h,p,_,_,_,_,_,_,small⟩ := dual w
    have lim := (small z zp zs).trans b
    have next {u c t : List A} (p : Plan u c t) (a : A) (le : (a::(t++[a])).length≤B) :
        2≤B ∧ fit u (B-2) := by
      obtain ⟨_,_,pal,sub,_⟩ := sound p; simp only [List.length_cons,List.length_append] at le
      exact ⟨by omega,t,pal,sub,by omega⟩
    cases p with
    | nil => exact Or.inl rfl
    | single a => exact Or.inr (Or.inl ⟨a,rfl,lim⟩)
    | pair a p => have n := next p a lim; exact Or.inr (Or.inr ⟨n.1,a,_,n.2,Or.inr (Or.inr rfl)⟩)
    | left a p => have n := next p a lim; exact Or.inr (Or.inr ⟨n.1,a,_,n.2,Or.inl rfl⟩)
    | right a p => have n := next p a lim; exact Or.inr (Or.inr ⟨n.1,a,_,n.2,Or.inr (Or.inl rfl)⟩)
  · rintro (rfl|⟨a,rfl,b⟩|⟨b,a,v,⟨h,hp,hs,hd⟩,eq⟩)
    · exact ⟨[],.nil,.slnil,Nat.zero_le _⟩
    · exact ⟨[a],.singleton _,List.Sublist.refl _,b⟩
    · refine ⟨a::(h++[a]),.cons_concat _ hp,?_,by simp; omega⟩
      rcases eq with rfl|rfl|rfl
      · exact (List.sublist_append_of_sublist_left hs).cons_cons _
      · exact (hs.append_right [a]).cons _
      · exact (hs.append_right [a]).cons_cons _

end PalInsert
