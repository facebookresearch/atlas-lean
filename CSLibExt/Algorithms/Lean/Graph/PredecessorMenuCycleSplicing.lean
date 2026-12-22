/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Predecessor-restricted splicing in rooted circular orders -/

@[expose] public section
namespace CycleSplice
open Finset

/-- **Splicing places the new label immediately after the first copy of its chosen predecessor.**
The list begins at the fixed root; a splice after its last item lands just before the
return edge to the root. In particular the representation is not quotiented by reversal.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies finite choices.
Defined here. -/
def put (a x : Nat) : List Nat → List Nat
  | [] => [] | b::s => if b=a then b::x::s else b::put a x s

/-- **A history builds the rooted ring in increasing arrival order.**
History lists store the newest choice first. Label zero is initially alone.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book supplies probabilistic
transitions. Defined here. -/
def circle : List Nat → List Nat
  | [] => [0] | a::s => put a (s.length+1) (circle s)

/-- **The decoder removes the newest arrival and reads its surviving predecessor.**
Failure means there is no such splice of the preceding rooted ring. At height zero
only the original singleton ring is accepted.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source gives finite choice
sequences; the inverse is local. Defined here. -/
def decode : Nat → List Nat → Option (List Nat)
  | 0,w => if w=[0] then some [] else none
  | n+1,w => do
    let pre := w.takeWhile (· != n+1)
    let a ← pre.getLast?
    let h ← decode n (w.erase (n+1))
    if w=put a (n+1) (w.erase (n+1)) then return a::h else none

/-- **The legal histories choose one older predecessor from the appropriate arrival menu.**
At step $j+1$ only labels below $j+1$ are eligible even if the menu mentions others.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text gives finite random choices.
Defined here. -/
def histories (M : Nat → Finset Nat) : Nat → Finset (List Nat)
  | 0 => {[]}
  | n+1 => (((M (n+1) ∩ range (n+1)) ×ˢ histories M n).image (fun v => v.1::v.2))

private theorem inv {a x : Nat} (w : List Nat) (am : a ∈ w) (fresh : x ∉ w) :
    (put a x w).erase x=w ∧ ((put a x w).takeWhile (· != x)).getLast?=some a ∧
      (put a x w).toFinset=insert x w.toFinset := by
  induction w with
  | nil => simp at am
  | cons b s ih =>
    have bx : b≠x := fun e => fresh (by simp [e]); have fr : x ∉ s := fun m => fresh (by simp [m])
    by_cases eq : b=a
    · subst a; simp [put,bx,insert_comm]
    · obtain ⟨e,t,f⟩ := ih ((List.mem_cons.mp am).resolve_left (Ne.symm eq)) fr
      have ne : (put a x s).takeWhile (· != x)≠[] := by intro z; simp [z] at t
      simp [put,eq,bx,e,t,f,List.getLast?_cons_of_ne_nil ne,insert_comm]

/-- **Every attainable rooted circle has one history, and the legal menu sizes multiply.**
Deleting the newest label recovers both its predecessor and the older circle. Iterating
that inverse either rejects the order or returns the unique generating history. A menu
at each time may forbid some earlier labels. Thus independent uniform choices over
nonempty menus yield equal probabilities for every attainable rooted circle; an empty
menu gives no circles and time zero gives one.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book gives probabilistic choices.
Predecessor-constrained splicing is local. Proved here. -/
theorem census (M : Nat → Finset Nat) (n : Nat) :
    let H := histories M n; let C := H.image circle
    (∀ h ∈ H,h.length=n ∧ (circle h).toFinset=range (n+1) ∧ decode n (circle h)=some h) ∧
    (∀ w,w ∈ C ↔ ∃ h ∈ H,decode n w=some h) ∧
    (∀ w ∈ C,∃! h,h ∈ H ∧ circle h=w) ∧ C.card=∏ i ∈ range n,(M (i+1) ∩ range (i+1)).card := by
  classical
  intro H C
  have left (n h) (hm : h ∈ histories M n) : h.length=n ∧ (circle h).toFinset=range (n+1) ∧
      decode n (circle h)=some h := by
    induction n generalizing h with
    | zero => have := mem_singleton.mp hm; subst h; simp [circle,decode]
    | succ n ih =>
      obtain ⟨⟨a,s⟩,m,rfl⟩ := mem_image.mp hm; obtain ⟨am,sm⟩ := mem_product.mp m
      obtain ⟨len,vs,d⟩ := ih s sm; have old : a ∈ circle s := by
        apply List.mem_toFinset.mp; rw [vs]; exact (mem_inter.mp am).2
      have fresh : n+1 ∉ circle s := by simp [←List.mem_toFinset,vs]
      obtain ⟨erase,last,fin⟩ := inv (x:=n+1) (circle s) old fresh
      simp only [circle,len,List.length_cons,fin,vs,←range_add_one]
      simp [decode,last,erase,d]
  have right (n w h) (hm : h ∈ histories M n) (dec : decode n w=some h) : circle h=w := by
    induction n generalizing w h with
    | zero => obtain rfl := mem_singleton.mp hm; by_cases e : w=[0] <;> simp_all [decode,circle]
    | succ n ih =>
      obtain ⟨⟨a,s⟩,m,rfl⟩ := mem_image.mp hm; obtain ⟨_,sm⟩ := mem_product.mp m
      cases e : (w.takeWhile (· != n+1)).getLast? with
      | none => simp [decode,e] at dec
      | some b => cases f : decode n (w.erase (n+1)) with
        | none => simp [decode,e,f] at dec
        | some g =>
          simp only [decode,e,f] at dec
          change (if w=put b (n+1) (w.erase (n+1)) then some (b::g) else none)=some (a::s) at dec
          by_cases eq : w=put b (n+1) (w.erase (n+1))
          · rw [ite_eq_left eq] at dec; obtain ⟨rfl,rfl⟩ := List.cons.inj (Option.some.inj dec)
            change put _ _ (circle _)=w; rw [(left n _ sm).1,ih _ _ sm f]; exact eq.symm
          · simp [eq] at dec
  have inj : Set.InjOn circle H := by
    intro a am b bm e; have h := congrArg (decode n) e
    rw [(left _ _ am).2.2,(left _ _ bm).2.2] at h; exact Option.some.inj h
  have size (k) : (histories M k).card=∏ i ∈ range k,(M (i+1) ∩ range (i+1)).card := by
    induction k with
    | zero => simp [histories]
    | succ k ih => rw [histories,card_image_of_injective,card_product,ih,prod_range_succ,mul_comm]
                   rintro ⟨a,s⟩ ⟨b,t⟩ e; simpa using e
  refine ⟨left n,?_,?_,(card_image_of_injOn inj).trans (size n)⟩
  · intro w; constructor
    · rintro m; obtain ⟨h,hm,rfl⟩ := mem_image.mp m; exact ⟨h,hm,(left _ _ hm).2.2⟩
    · rintro ⟨h,hm,e⟩; exact mem_image.mpr ⟨h,hm,right n w h hm e⟩
  · intro w wm; obtain ⟨h,hm,rfl⟩ := mem_image.mp wm; exact ⟨h,⟨hm,rfl⟩,fun s v => inj v.1 hm v.2⟩

/-- **Unrestricted predecessor choices give every rooted labelled circle with equal frequency.**
After $n$ insertions the tail after the fixed root ranges over every permutation of
labels one through $n$. There are $n!$ such circles, with no reversal identification.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, §7.1, probabilistic transition choices, p. 116,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The text supplies uniform finite
choices. The cyclic construction is local. Proved here. -/
theorem full (n : Nat) :
    let C := (histories range n).image circle
    C=(List.range' 1 n).permutations.toFinset.image (0::·) ∧ C.card=n.factorial := by
  intro C
  have count := (census range n).2.2.2
  have fact (k : Nat) : (∏ i ∈ range k,(range (i+1) ∩ range (i+1)).card)=k.factorial := by
    induction k with
    | zero => simp
    | succ k ih => rw [prod_range_succ,ih]; simp [Nat.factorial_succ,mul_comm]
  change C.card=_ at count; rw [fact] at count
  have perm (a x : Nat) (w : List Nat) (am : a ∈ w) : (put a x w).Perm (x::w) := by
    induction w with
    | nil => simp at am
    | cons b w ih => by_cases e : b=a
                     · subst b; simpa [put] using List.Perm.swap x a w
                     · rw [put,ite_eq_right e]
                       exact ((ih ((List.mem_cons.mp am).resolve_left (Ne.symm e))).cons b).trans
                         (List.Perm.swap x b w)
  have rooted (k h) (hm : h ∈ histories range k) :
      ∃ t,circle h=0::t ∧ t.Perm (List.range' 1 k) := by
    induction k generalizing h with
    | zero => obtain rfl := mem_singleton.mp hm; exact ⟨[],rfl,.nil⟩
    | succ k ih =>
      obtain ⟨⟨a,s⟩,m,rfl⟩ := mem_image.mp hm; obtain ⟨am,sm⟩ := mem_product.mp m
      obtain ⟨t,eq,tr⟩ := ih s sm; obtain ⟨len,fin,_⟩ := (census range k).1 s sm
      have old : a ∈ circle s := by apply List.mem_toFinset.mp; rw [fin]; exact (mem_inter.mp am).2
      have pp := (perm a (k+1) (circle s) old); rw [eq] at pp
      obtain ⟨u,shape⟩ : ∃ u,put a (k+1) (0::t)=0::u := by rw [put]; split_ifs <;> exact ⟨_,rfl⟩
      refine ⟨u,by simp [circle,len,eq,shape],?_⟩; rw [shape] at pp
      have pu := (pp.trans (List.Perm.swap 0 (k+1) t)).cons_inv
      rw [List.range'_concat]; simp only [one_mul,Nat.one_add]; exact (pu.trans (tr.cons _)).trans
        (List.perm_append_singleton ..).symm
  have sub : C ⊆ (List.range' 1 n).permutations.toFinset.image (0::·) := by
    intro w m; obtain ⟨h,hm,rfl⟩ := mem_image.mp m; obtain ⟨t,e,p⟩ := rooted _ _ hm
    exact mem_image.mpr ⟨t,List.mem_toFinset.mpr (List.mem_permutations.mpr p),e.symm⟩
  refine ⟨eq_of_subset_of_card_le sub ?_,count⟩
  rw [card_image_of_injective _ List.cons_injective,List.toFinset_card_of_nodup
    (List.nodup_permutations _ (List.nodup_range' ..)),List.length_permutations,count]; simp

end CycleSplice
