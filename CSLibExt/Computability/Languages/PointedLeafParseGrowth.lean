/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Tree.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic

/-! # Exact growth fibers for ordered binary parse shapes -/

@[expose] public section
namespace PointGrow
open BinaryTree Finset

/-- **A frame stores which child contains the mark and the entire opposite sibling.**
True means the mark lies in the right child. An empty binary tree is a leaf.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
full binary parse shapes. Defined here. -/
abbrev Frame := Bool × BinaryTree Unit

/-- **Plugging reconstructs a tree from a root-first stack of frames and one hole filler.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies two ordered child positions. Defined here. -/
def plug : List Frame → BinaryTree Unit → BinaryTree Unit
  | [],s => s
  | (b,u)::c,s => if b then node () u (plug c s) else node () (plug c s) u

/-- **A site consists of an outer context and its selected subtree.**
A predicate filters which subtrees may be selected; the root itself is a site.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies binary parse shapes. Defined here. -/
def sites (keep : BinaryTree Unit → Bool) : BinaryTree Unit → Finset (List Frame × BinaryTree Unit)
  | nil => if keep nil then {([],nil)} else ∅
  | node a l r => (if keep (node a l r) then {([],node a l r)} else ∅) ∪
      (sites keep l).image (fun z => ((false,r)::z.1,z.2)) ∪
      (sites keep r).image (fun z => ((true,l)::z.1,z.2))

/-- **A growth history makes an arbitrary old subtree the sibling of a fresh leaf.**
The first frame records the orientation of the new leaf and the old subtree; the
remaining list goes outward from the insertion site, nearest ancestor first.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered full binary shapes. Defined here. -/
def grow (h : Frame × List Frame) := plug (h.1::h.2).reverse nil

/-- **Every output with $n+1$ internal nodes has exactly $n+2$ one-leaf growth histories.**
Any original shape with $n$ internal nodes has $2n+1$ possible insertion sites, each
with two orientations. Reconstructing a fixed nonterminal output gives one history
per leaf. Removing that leaf and promoting its sibling recovers the initial shape,
with one fewer internal node. Equal children still give distinct marked choices.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse trees, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies the full binary parse shapes. Proved here. -/
theorem fibers (t u : BinaryTree Unit) (nonleaf : u ≠ nil) :
    (∀ c s,(c,s) ∈ sites (fun _ => true) t ↔ plug c s=t) ∧
    (sites (fun _ => true) t).card=2*t.numNodes+1 ∧
    Nat.card {h : Frame × List Frame // grow h=u}=u.numNodes+1 ∧
    ∀ h,grow h=u → (plug h.2.reverse h.1.2).numNodes+1=u.numNodes := by
  classical
  let add (f : Frame) (z : List Frame × BinaryTree Unit) := (f::z.1,z.2)
  have inj (f) : Function.Injective (add f) := by rintro ⟨a,b⟩ ⟨c,d⟩ e; simpa [add] using e
  have mem (k : BinaryTree Unit → Bool) (t : BinaryTree Unit) (c s) :
      (c,s) ∈ sites k t ↔ k s=true ∧ plug c s=t := by
    induction t generalizing c s with
    | nil => cases c with
      | nil => by_cases h : k nil=true <;> simp [sites,plug,h] <;> grind
      | cons f c => obtain ⟨b,v⟩ := f; cases b <;> by_cases e : k nil <;> simp [sites,plug,e]
    | node a l r il ir =>
      cases a; cases c with
      | nil => by_cases e : k (node () l r)=true <;> simp [sites,plug,e] <;> grind
      | cons f c => obtain ⟨b,v⟩ := f; cases b <;> simp [sites,plug,mem_image,il,ir]
                    all_goals split_ifs <;> simp_all <;> grind
  have step (k : BinaryTree Unit → Bool) (l r : BinaryTree Unit) :
      (sites k (node () l r)).card=(k (node () l r)).toNat+(sites k l).card+(sites k r).card := by
    let A := (sites k l).image (add (false,r)); let B := (sites k r).image (add (true,l))
    let root : Finset (List Frame × BinaryTree Unit) := {([],node () l r)}
    have rl : Disjoint root A := by simp [root,A,add,mem_image]
    have rr : Disjoint root B := by simp [root,B,add,mem_image]
    have lr : Disjoint A B := by
      apply disjoint_left.mpr; intro z m h; obtain ⟨x,_,rfl⟩ := mem_image.mp m
      obtain ⟨y,_,eq⟩ := mem_image.mp h; simp [add] at eq
    have ca := card_image_of_injective (sites k l) (inj (false,r))
    have cb := card_image_of_injective (sites k r) (inj (true,l))
    change ((if k _ then root else ∅) ∪ A ∪ B).card=_
    cases e : k (node () l r) with
    | false => simp only [Bool.false_eq_true,ite_false,empty_union,Bool.toNat_false,zero_add]
               rw [card_union_of_disjoint lr,ca,cb]
    | true => simp only [ite_true,Bool.toNat_true]; rw [card_union_of_disjoint
                (Finset.disjoint_union_left.mpr ⟨rr,lr⟩),card_union_of_disjoint rl,ca,cb]
              simp [root]
  let leaf := fun t : BinaryTree Unit => decide (t=nil)
  have sizes (v : BinaryTree Unit) : (sites (fun _ => true) v).card=2*v.numNodes+1 ∧
      (sites leaf v).card=v.numNodes+1 := by
    induction v with
    | nil => simp [sites,leaf,numNodes]
    | node a l r il ir => cases a; rw [step,step]; simp [leaf,numNodes,il,ir]; omega
  let E := {h : Frame × List Frame // grow h=u}
  let f (h : E) : sites leaf u := ⟨((h.val.1::h.val.2).reverse,nil),
    (mem ..).2 ⟨rfl,h.property⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨⟨x,xs⟩,m⟩ ⟨⟨y,ys⟩,n⟩ eq; have := congrArg (fun z : sites leaf u => z.val.1.reverse) eq
      apply Subtype.ext; simpa [f,Prod.mk.injEq] using this
    · rintro ⟨⟨c,s⟩,sm⟩; obtain ⟨ks,g⟩ := (mem ..).1 sm; have sn : s=nil := by simpa [leaf] using ks
      subst s; cases e : c.reverse with
      | nil => have cn : c=[] := by simpa using congrArg List.reverse e
               subst c; exact (nonleaf g.symm).elim
      | cons x xs => have ec : (x::xs).reverse=c := by rw [←e,List.reverse_reverse]
                     exact ⟨⟨(x,xs),by simpa [grow,ec] using g⟩,Subtype.ext (by simp [f,ec])⟩
  have count := Nat.card_congr (Equiv.ofBijective f bij)
  refine ⟨fun c s => by simpa using mem (fun _ => true) t c s,(sizes t).1,?_,?_⟩
  · simpa [E,Nat.card_eq_fintype_card,(sizes u).2] using count
  · rintro ⟨⟨b,s⟩,cs⟩ rfl; have addSize (c : List Frame) (v w : BinaryTree Unit)
        (h : v.numNodes+1=w.numNodes) : (plug c v).numNodes+1=(plug c w).numNodes := by
        induction c with
        | nil => exact h
        | cons f c ih => obtain ⟨k,o⟩ := f; cases k <;> simp [plug,numNodes] <;> omega
    have app (c d : List Frame) (t : BinaryTree Unit) : plug (c++d) t=plug c (plug d t) := by
      induction c with
      | nil => rfl
      | cons f c ih => cases f with | mk b s => cases b <;> simp [plug,ih]
    simp only [grow,List.reverse_cons,app]; apply addSize; cases b <;> simp [plug,numNodes]

end PointGrow
