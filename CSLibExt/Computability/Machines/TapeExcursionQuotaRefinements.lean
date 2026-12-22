/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-! # Restoring return markers around an ordered half-tape excursion log -/

@[expose] public section
namespace TripQuota
open Finset

/-- **A restored log has a marker for each return to base and a record for each higher trip.**
Each outer trip starts by stepping off the base and ends by returning there. An
empty block is an immediate return. Higher trip records can be identical.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies head moves on a tape. The two-level log is local. Defined here. -/
def emit {A : Type*} : List (List A) → List (Option A)
  | [] => [] | v::vs => v.map some ++ none::emit vs

/-- **A compatible grouping splits the retained upper trips into consecutive admissible blocks.**
A different quota menu applies to each successive base trip. The last index is the
number of base trips that returned without making a higher trip.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape motion. The return projection and quotas are local. Defined here. -/
def Fits {A : Type*} (cap : List (Finset Nat)) (u : List A) (k : Nat) (b : List (List A)) :=
  b.flatten=u ∧ List.Forall₂ (fun (c : Finset Nat) (v : List A) => v.length ∈ c) cap b ∧
    b.countP List.isEmpty=k

/-- **The inventory counts refinements by the number of immediate base returns.**
The prefix size determines exactly which upper trips the first block contains.
Trying size zero uses one immediate return; all other choices leave that count alone.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape positions. The count is local. Defined here. -/
def ways : List (Finset Nat) → Nat → Nat → Nat
  | [],n,k => if n=0 ∧ k=0 then 1 else 0
  | c::cs,n,k => ∑ j ∈ c.filter (fun j => j ≤ n ∧ (j≠0 ∨ 0 < k)),
      ways cs (n-j) (k-(if j=0 then 1 else 0))

/-- **The inventory counts distinct marked logs rather than derivations of the same output.**
Fix the order of all higher trips, the separate base-trip quotas and the requested
number of immediate turns. The recurrence depends on the higher log only through
its length, yet counts exactly the compatible marked words, even with repeated tags.
Reading off the markers uniquely recovers the grouping; deleting them recovers the
projected log. The empty schedule and an impossible quota are included.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
head motion. The projection fiber enumeration is local. Proved here. -/
theorem restore {A : Type*} (cap : List (Finset Nat)) (u : List A) (k : Nat) :
    Function.Injective (@emit A) ∧
    ∃ W : Finset (List (Option A)),(∀ w,w ∈ W ↔ ∃ b,Fits cap u k b ∧ emit b=w) ∧
      W.card=ways cap u.length k ∧ ∀ w ∈ W,w.filterMap id=u := by
  classical
  let add (o : Option A) (b : List (List A)) := match o,b with
    | none,_ => []::b | some a,v::vs => (a::v)::vs | some _,[] => []
  let parse : List (Option A) → List (List A) := List.foldr add []
  have decode (b : List (List A)) : parse (emit b)=b := by
    induction b with
    | nil => rfl
    | cons v b ih =>
      change parse (v.map some ++ none::emit b)=v::b
      induction v with
      | nil => change []::parse (emit b)=[]::b; rw [ih]
      | cons a v iv =>
        change add (some a) (parse (v.map some ++ none::emit b))=(a::v)::b
        rw [iv]
  have inject : Function.Injective (@emit A) := fun v w h => by
    simpa only [decode] using congrArg parse h
  have project (b : List (List A)) : (emit b).filterMap id=b.flatten := by
    induction b with
    | nil => rfl
    | cons v b ih => simpa [emit,List.filterMap_append,List.filterMap_map] using congrArg (v++·) ih
  have groups (cs : List (Finset Nat)) (v : List A) (d : Nat) : ∃ S : Finset (List (List A)),
      (∀ b,b ∈ S ↔ Fits cs v d b) ∧ S.card=ways cs v.length d := by
    induction cs generalizing v d with
    | nil =>
      refine ⟨if v=[] ∧ d=0 then {[]} else ∅,?_,?_⟩
      · intro b; cases b <;> by_cases eq : v=[] ∧ d=0 <;> simp [Fits,eq]; grind
      · split_ifs with h <;> simp_all [ways]
    | cons c cs ih =>
      let K := c.filter (fun j => j ≤ v.length ∧ (j≠0 ∨ 0 < d))
      let empty (j : Nat) := if j=0 then 1 else 0
      let S (j : Nat) := (ih (v.drop j) (d-empty j)).choose
      have spec j := (ih (v.drop j) (d-empty j)).choose_spec
      let B (j : Nat) := (S j).image (v.take j::·)
      refine ⟨K.biUnion B,?_,?_⟩
      · intro b; constructor
        · intro m; obtain ⟨j,jm,img⟩ := mem_biUnion.mp m
          obtain ⟨t,tm,rfl⟩ := mem_image.mp img; obtain ⟨jc,lim,free⟩ := mem_filter.mp jm
          obtain ⟨flat,each,ct⟩ := ((spec j).1 t).1 tm
          have sz : (v.take j).length=j := by simp [List.length_take,lim]
          refine ⟨by simp [flat],.cons (by rw [sz]; exact jc) each,?_⟩
          rw [List.countP_cons,ct]; have h : (v.take j).isEmpty=true ↔ j=0 := by
            rw [List.isEmpty_iff]; constructor
            · intro e; rw [e] at sz; exact sz.symm
            · rintro rfl; rfl
          by_cases z : j=0 <;> simp [empty,h,z]; omega
        · cases b with
          | nil => rintro ⟨_,h,_⟩; cases h
          | cons t b =>
            rintro ⟨flat,each,ct⟩; cases each with | cons m rest =>
              change t++b.flatten=v at flat; subst v
              have sz : t.length ≤ (t++b.flatten).length := by simp
              have e : d-empty t.length=b.countP List.isEmpty := by
                rw [←ct,List.countP_cons]; cases t <;> simp [empty]
              apply mem_biUnion.mpr; refine ⟨t.length,mem_filter.mpr ⟨m,sz,?_⟩,?_⟩
              · cases t <;> simp_all; omega
              · apply mem_image.mpr; refine ⟨b,((spec _).1 _).2 ?_,by simp⟩
                exact ⟨by simp,rest,e.symm⟩
      · have dis : (K : Set Nat).PairwiseDisjoint B := by
          intro i im j jm ne; apply disjoint_left.mpr; intro b bm bn
          obtain ⟨v',_,rfl⟩ := mem_image.mp bm; obtain ⟨w',_,eq⟩ := mem_image.mp bn
          have h := congrArg List.length (List.cons.inj eq).1
          have li := (mem_filter.mp im).2.1; have lj := (mem_filter.mp jm).2.1
          simp [List.length_take,li,lj,Ne.symm ne] at h
        rw [card_biUnion dis,ways]; apply sum_congr rfl; intro j _
        rw [card_image_of_injective _ List.cons_injective,(spec j).2,List.length_drop]
  obtain ⟨S,fit,size⟩ := groups cap u k
  refine ⟨inject,S.image emit,?_,by rw [card_image_of_injective _ inject,size],?_⟩
  · intro w; simp [mem_image,fit]
  · intro w wm; obtain ⟨b,bm,rfl⟩ := mem_image.mp wm; exact (project b).trans ((fit b).1 bm).1

/-- **A half-tape walk fails if it tries to step left at zero.**
True steps right, false steps left; success reports the final address.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
unit tape motion. Defined here. -/
def walk : Nat → List Bool → Option Nat
  | h,[] => some h | h,true::v => walk (h+1) v
  | 0,false::_ => none | h+1,false::v => walk h v

/-- **Every grouping of genuine higher excursions expands to a legal closed unit-step walk.**
If every upper record describes a closed nonnegative head walk, interpret a block
by stepping right, playing its records there, and stepping left. Concatenating the
expanded blocks returns to the original base, with one outward-return pair per block.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, tape cells and head motion, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the head's unit moves. The return-log expansion is local. Proved here. -/
theorem physical {A : Type*} (steps : A → List Bool) (closed : ∀ a, walk 0 (steps a) = some 0)
    (b : List (List A)) :
    let word := b.flatMap (fun v => true::(v.flatMap steps ++ [false]))
    (∀ h,walk h word=some h) ∧ word.length=2*b.length+(b.flatten.flatMap steps).length := by
  intro word
  have lift (u : List Bool) (s t) (ok : walk s u=some t) (h) : walk (s+h) u=some (t+h) := by
    induction u generalizing s t with
    | nil => simpa [walk] using congrArg (Option.map (·+h)) ok
    | cons dir u ih => cases dir with
      | true => change walk (s+h+1) u=_; rw [show s+h+1=s+1+h by omega]; exact ih _ _ ok
      | false => cases s with
        | zero => contradiction
        | succ s => rw [Nat.succ_add]; exact ih _ _ ok
  have app (u v : List Bool) (s t) (ok : walk s u=some t) : walk s (u++v)=walk t v := by
    induction u generalizing s t with
    | nil => simp [walk] at ok; subst t; rfl
    | cons dir u ih => cases dir <;> cases s <;> first | exact ih _ _ ok | contradiction
  have block (v : List A) (h) : walk h (v.flatMap steps)=some h := by
    induction v with
    | nil => rfl
    | cons a v ih =>
      rw [List.flatMap_cons,app _ _ _ _ (by simpa using lift _ _ _ (closed a) h)]; exact ih
  dsimp only [word]; constructor
  · intro h; induction b with
    | nil => rfl
    | cons v bs ih =>
      simp only [List.flatMap_cons,List.cons_append,List.append_assoc,walk]
      rw [app _ _ _ _ (block v (h+1))]; exact ih
  · induction b with
    | nil => rfl
    | cons v bs ih => simp [ih,List.flatMap_append]; omega

end TripQuota
