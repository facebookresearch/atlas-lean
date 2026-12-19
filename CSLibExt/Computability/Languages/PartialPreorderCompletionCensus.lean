/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Free
public import Mathlib.Data.Finset.Image
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Masked preorder serializations of full binary forests -/

@[expose] public section
namespace PreorderFill
open Finset FreeMagma

/-- **A tree emits a fork marker before both ordered children and a leaf marker at a terminal.**

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
full binary parse shapes. The tag order is local. Defined here. -/
def code : FreeMagma Unit → List Bool
  | .of _ => [false] | .mul l r => true::(code l++code r)

/-- **Pending root slots increase at a fork and decrease at a leaf.**
A token cannot be read when no slot remains. This check also supports incomplete prefixes.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
binary branching. The slot scan is local. Defined here. -/
def scan : Nat → List Bool → Option Nat
  | n,[] => some n | 0,_::_ => none
  | n+1,b::w => scan (if b then n+2 else n) w

/-- **The census counts all choices through per-clock tag menus between two slot counts.**
The value at terminal slot count zero counts complete forest encodings.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives two
child positions. The partial-record count is local. Defined here. -/
def ways : List (Finset Bool) → Nat → Nat → Nat
  | [],i,j => if i=j then 1 else 0
  | _::_,0,_ => 0
  | s::ss,i+1,j => (if false ∈ s then ways ss i j else 0)+(if true ∈ s then ways ss (i+2) j else 0)

/-- **Masked forest counts and per-clock feasibility factor through the pending slot count.**
A finished tag word represents a unique ordered forest of the prescribed root count.
At a masked clock, select one bit and split the other menus into prefix and suffix.
Its completion count is a finite sum of prefix multiplicities times suffix counts
from the updated slot count. Testing the two bits separately identifies forced tags.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 5,
§5.8, full binary parse shapes, p. 15,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
ordered parse trees. The masked census and factorization are local. Proved here. -/
theorem census (ss : List (Finset Bool)) (i j : Nat) :
    (∀ w,scan i w=some 0 ↔ ∃! f : List (FreeMagma Unit),f.length=i ∧ f.flatMap code=w) ∧
    (∃ W : Finset (List Bool),(∀ w,w ∈ W ↔ List.Forall₂ (fun m b => b ∈ m) ss w ∧ scan i w=some j) ∧
      W.card=ways ss i j) ∧
    ∀ bs (b : Bool),ways (ss++{b}::bs) i j=∑ k ∈ range (i+ss.length+1),
      ways ss i k * (if k=0 then 0 else ways bs (if b then k+1 else k-1) j) := by
  have tree (t : FreeMagma Unit) (v : List Bool) (n) : scan (n+1) (code t++v)=scan n v := by
    induction t generalizing n v with
    | ih1 a => rfl
    | ih2 l r il ir => change scan (n+2) ((code l++code r)++v)=_; rw [List.append_assoc,il,ir]
  have sound (f : List (FreeMagma Unit)) : scan f.length (f.flatMap code)=some 0 := by
    induction f with
    | nil => rfl
    | cons t f ih => rw [List.flatMap_cons,List.length_cons,tree]; exact ih
  let pop : Bool → List (FreeMagma Unit) → List (FreeMagma Unit)
    | false,f => .of ()::f | true,l::r::f => .mul l r::f | true,_ => []
  let read := List.foldr pop ([] : List (FreeMagma Unit))
  have single (t : FreeMagma Unit) (w : List Bool) : read (code t++w)=t::read w := by
    induction t generalizing w with
    | ih1 a => cases a; rfl
    | ih2 l r il ir =>
      change pop true (read ((code l++code r)++w))=_; rw [List.append_assoc,il,ir]; rfl
  have inverse (f : List (FreeMagma Unit)) : read (f.flatMap code)=f := by
    induction f with | nil => rfl | cons t f ih => rw [List.flatMap_cons,single,ih]
  have realize (w : List Bool) (n) (h : scan n w=some 0) :
      (read w).length=n ∧ (read w).flatMap code=w := by
    induction w generalizing n with
    | nil => obtain rfl := Option.some.inj h; exact ⟨rfl,rfl⟩
    | cons b w ih => cases n with
      | zero => contradiction
      | succ n =>
        cases b
        · obtain ⟨len,v⟩ := ih n h
          change (FreeMagma.of ()::read w).length=_ ∧ false::(read w).flatMap code=false::w
          rw [List.length_cons,len,v]; exact ⟨rfl,rfl⟩
        · obtain ⟨len,v⟩ := ih (n+2) h
          cases e : read w with
          | nil => simp [e] at len
          | cons l f => cases f with
            | nil => simp [e] at len
            | cons r f =>
              change (pop true (read w)).length=_ ∧ (pop true (read w)).flatMap code=_
              rw [e]; simp only [e,List.length_cons] at len
              simp only [e,List.flatMap_cons] at v
              exact ⟨by dsimp [pop]; simp; omega,by dsimp [pop]; simp [code,←v]⟩
  refine ⟨?_,?_,?_⟩
  · intro w; constructor
    · intro h; exact ⟨read w,realize w i h,fun f p => by rw [←p.2,inverse]⟩
    · rintro ⟨f,⟨rfl,rfl⟩,_⟩; exact sound f
  · induction ss generalizing i with
    | nil => refine ⟨if i=j then {[]} else ∅,?_,?_⟩
             · intro w; by_cases eq : i=j <;> cases w <;> simp [eq,scan]
             · by_cases eq : i=j <;> simp [ways,eq]
    | cons m ms ih => cases i with
      | zero => exact ⟨∅,fun w => by cases w <;> simp [scan],rfl⟩
      | succ n =>
        obtain ⟨L,l,ls⟩ := ih n; obtain ⟨R,r,rs⟩ := ih (n+2)
        let B (b : Bool) := if b ∈ m then (if b then R else L).image (b::·) else ∅
        refine ⟨B false ∪ B true,?_,?_⟩
        · intro w; cases w with
          | nil => simp [B]; split_ifs <;> simp
          | cons b w => cases b <;> by_cases left : false ∈ m <;> by_cases right : true ∈ m <;>
                          simp [B,left,right,l,r,scan,List.forall₂_cons]
        · have dis : Disjoint (B false) (B true) := by
            apply disjoint_left.mpr; intro w lm rm; dsimp [B] at lm rm
            split_ifs at * <;> simp_all; grind
          rw [card_union_of_disjoint dis,ways]; dsimp [B]; split_ifs <;>
          simp [card_image_of_injective _ List.cons_injective,ls,rs]
  · intro bs b; let term (k : Nat) := if k=0 then 0 else ways bs (if b then k+1 else k-1) j
    have beyond (v : List (Finset Bool)) (n k : Nat) (h : n+v.length < k) : ways v n k=0 := by
      induction v generalizing n with
      | nil => simp [ways,show n≠k by simp at h; omega]
      | cons s v ih => cases n with
        | zero => rfl
        | succ n =>
          have l := ih n (by simp at h; omega); have r := ih (n+2) (by simp at h; omega)
          simp [ways,l,r]
    have pad (v n m) (h : n+v.length+1 ≤ m) :
        (∑ k ∈ range m,ways v n k*term k)=∑ k ∈ range (n+v.length+1),ways v n k*term k := by
      symm; apply sum_subset_zero_on_sdiff (range_mono h) _ (fun _ _ => rfl)
      intro k outside; have lo := (mem_sdiff.mp outside).2; simp at lo
      rw [beyond _ _ _ (by omega),zero_mul]
    induction ss generalizing i with
    | nil =>
      change ways ({b}::bs) i j=∑ k ∈ range (i+0+1),ways [] i k*term k
      have eq : (∑ k ∈ range (i+0+1),ways [] i k*term k)=term i := by
        simp only [ways,ite_mul,one_mul,zero_mul,sum_ite_eq]; simp
      rw [eq]; cases i with
      | zero => simp [ways,term]
      | succ n => cases b <;> simp [ways,term]
    | cons m ms ih =>
      cases i with
      | zero => simp [ways]
      | succ n =>
        rw [List.cons_append,ways]; simp only [ways,add_mul,ite_mul,zero_mul,sum_add_distrib,
          sum_ite_irrel,sum_const_zero]; simp only [List.length_cons]
        change _=(if false ∈ m then ∑ k ∈ range _,ways ms n k*term k else 0)+
          (if true ∈ m then ∑ k ∈ range _,ways ms (n+2) k*term k else 0)
        rw [pad ms n _ (by omega),pad ms (n+2) _ (by omega)]; rw [ih,ih]

end PreorderFill
