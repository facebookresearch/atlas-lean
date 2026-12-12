/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Int.Basic
public import Mathlib.Order.Bounds.Basic
import Mathlib.Tactic

/-! # Single-head service of two ordered tape queues -/

@[expose] public section
namespace QueueWeave
open Finset

/-- **A tagged schedule consumes one indicated queue head on each step.**
The outcome is absent if a tag selects an empty queue or the schedule leaves any
requests unserved. Travel counts unit moves between consecutive service positions.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head positions and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unit tape moves. Defined here. -/
def bill (p : Int) (xs ys : List Int) : List Bool → Option Nat
  | [] => if xs=[] ∧ ys=[] then some 0 else none
  | false::s => match xs with
    | [] => none | a::u => (bill a u ys s).map ((a-p).natAbs+·)
  | true::s => match ys with
    | [] => none | b::v => (bill b xs v s).map ((b-p).natAbs+·)

/-- **The dynamic table returns minimum remaining travel and the number of minimizing schedules.**
Either nonempty queue may be chosen next. Tied continuation costs count separately
because their first tags differ, even at coincident addresses.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head positions and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the head positions. Defined here. -/
def table (p : Int) : List Int → List Int → Nat × Nat
  | [],[] => (0,1)
  | a::u,[] => let v := table a u []; ((a-p).natAbs+v.1,v.2)
  | [],b::v => let z := table b [] v; ((b-p).natAbs+z.1,z.2)
  | a::u,b::v =>
    let x := table a u (b::v); let y := table b (a::u) v
    let l := (a-p).natAbs+x.1; let r := (b-p).natAbs+y.1
    (min l r,(if l≤r then x.2 else 0)+(if r≤l then y.2 else 0))
termination_by xs ys => xs.length+ys.length

private def masks : Nat → Finset (List Bool)
  | 0 => {[]}
  | n+1 => (masks n).image (false::·) ∪ (masks n).image (true::·)
private theorem mem_masks (s : List Bool) (n : Nat) : s ∈ masks n ↔ s.length=n := by
  induction n generalizing s with
  | zero => simp [masks]
  | succ n ih => cases s with | nil => simp [masks] | cons b s => cases b <;> simp [masks,ih]
private def winners (p : Int) (x y : List Int) (d : Nat) :=
  (masks (x.length+y.length)).filter (fun s => bill p x y s=some d)

/-- **The two-queue table gives attainable minimum travel and the exact multiplicity.**
Both orders inside the queues are fixed; equal sites and duplicate requests are
allowed. Every minimizing Boolean schedule is counted once. With two empty queues
the single empty schedule travels zero. Neither queuing decisions nor costs depend
on the absolute origin of the tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head positions and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
unit tape motion. Proved here. -/
theorem optimum (p : Int) (x y : List Int) :
    IsLeast {c | ∃ s,bill p x y s=some c} (table p x y).1 ∧
    ∃ W : Finset (List Bool),(∀ s,s ∈ W ↔ bill p x y s=some (table p x y).1) ∧
      W.card=(table p x y).2 := by
  classical
  have len (p x y s c) (h : bill p x y s=some c) : s.length=x.length+y.length := by
    induction s generalizing p x y c with
    | nil => simp [bill] at h; grind
    | cons b s ih => cases b <;> cases x <;> cases y <;>
        simp_all [bill,Option.map_eq_some_iff] <;> grind
  have wm (p x y c s) : s ∈ winners p x y c ↔ bill p x y s=some c := by
    rw [winners,mem_filter,mem_masks]; exact ⟨And.right,fun h => ⟨len _ _ _ _ _ h,h⟩⟩
  have core (p x y) : IsLeast {c | ∃ s,bill p x y s=some c} (table p x y).1 ∧
      (winners p x y (table p x y).1).card=(table p x y).2 := by
    induction p,x,y using table.induct with
    | case1 p =>
      rw [table]; refine ⟨⟨⟨[],rfl⟩,fun _ _ => Nat.zero_le _⟩,?_⟩
      have eq : winners p [] [] 0={[]} := by
        ext s; rw [wm,mem_singleton]; constructor
        · intro h; have l := len _ _ _ _ _ h; simpa using l
        · rintro rfl; rfl
      rw [eq,card_singleton]
    | case2 p a u ih =>
      obtain ⟨⟨⟨s,hit⟩,lb⟩,sz⟩ := ih; rw [table]
      constructor
      · refine ⟨⟨false::s,by simp [bill,hit]⟩,?_⟩; rintro c ⟨t,ht⟩
        cases t with | nil => simp [bill] at ht | cons b t =>
          cases b <;> simp only [bill,Option.map_eq_some_iff,reduceCtorEq] at ht
          obtain ⟨d,e,rfl⟩ := ht; exact Nat.add_le_add_left (lb ⟨t,e⟩) _
      · rw [←sz]; have eq : winners p (a::u) [] ((a-p).natAbs+(table a u []).1)=
            (winners a u [] (table a u []).1).image (false::·) := by
          ext t; rw [wm]; cases t with | nil => simp [bill] | cons b t =>
            cases b <;> simp [bill,wm,Option.map_eq_some_iff]
        rw [eq,card_image_of_injective]; exact List.cons_injective
    | case3 p b v ih =>
      obtain ⟨⟨⟨s,hit⟩,lb⟩,sz⟩ := ih; rw [table]
      constructor
      · refine ⟨⟨true::s,by simp [bill,hit]⟩,?_⟩; rintro c ⟨t,ht⟩
        cases t with | nil => simp [bill] at ht | cons a t =>
          cases a <;> simp only [bill,Option.map_eq_some_iff,reduceCtorEq] at ht
          obtain ⟨d,e,rfl⟩ := ht; exact Nat.add_le_add_left (lb ⟨t,e⟩) _
      · rw [←sz]; have eq : winners p [] (b::v) ((b-p).natAbs+(table b [] v).1)=
            (winners b [] v (table b [] v).1).image (true::·) := by
          ext t; rw [wm]; cases t with | nil => simp [bill] | cons c t =>
            cases c <;> simp [bill,wm,Option.map_eq_some_iff]
        rw [eq,card_image_of_injective]; exact List.cons_injective
    | case4 p a u b v il ir =>
      let l := (a-p).natAbs+(table a u (b::v)).1; let r := (b-p).natAbs+(table b (a::u) v).1
      obtain ⟨⟨⟨s,sl⟩,lb⟩,lc⟩ := il; obtain ⟨⟨⟨t,tr⟩,rb⟩,rc⟩ := ir
      let L := (winners a u (b::v) (table a u (b::v)).1).image (false::·)
      let R := (winners b (a::u) v (table b (a::u) v).1).image (true::·)
      have lowL (s d) (h : bill a u (b::v) s=some d) := lb ⟨s,h⟩
      have lowR (t d) (h : bill b (a::u) v t=some d) := rb ⟨t,h⟩
      rw [table]; constructor
      · constructor
        · rcases le_total l r with le|le
          · exact ⟨false::s,by simp [bill,sl,l,r,min_eq_left le]⟩
          · exact ⟨true::t,by simp [bill,tr,l,r,min_eq_right le]⟩
        · rintro c ⟨h,hh⟩; cases h with | nil => simp [bill] at hh | cons z w =>
            cases z <;> simp only [bill,Option.map_eq_some_iff] at hh
            · obtain ⟨d,e,rfl⟩ := hh
              exact le_trans (min_le_left ..) (Nat.add_le_add_left (lowL _ _ e) _)
            · obtain ⟨d,e,rfl⟩ := hh
              exact le_trans (min_le_right ..) (Nat.add_le_add_left (lowR _ _ e) _)
      · let U := if l≤r then L else ∅; let V := if r≤l then R else ∅
        have dis : Disjoint U V := by
          apply disjoint_left.mpr; intro w m n; dsimp [U,V,L,R] at m n
          split_ifs at m n <;> simp_all
          grind
        have eq : winners p (a::u) (b::v) (min l r)=U ∪ V := by
          ext h; rw [wm]; cases h with
          | nil => simp [bill,U,V,L,R]; split_ifs <;> simp
          | cons z w =>
            have align (d m v : Nat) (o : Option Nat) (lb : ∀ k,o=some k → m≤k) :
                o.map (d+·)=some (min (d+m) v) ↔ d+m≤v ∧ o=some m := by
              cases o with
              | none => simp
              | some k => have z := lb k rfl; simp; omega
            cases z
            · have e := align (a-p).natAbs _ r _ (lowL w)
              change (bill a u (b::v) w).map _=some (min l r) ↔ _
              rw [e]; change l≤r ∧ _ ↔ _
              by_cases h : l≤r <;> by_cases g : r≤l <;> simp [U,V,L,R,h,g,wm]
            · have e := align (b-p).natAbs _ l _ (lowR w)
              change (bill b (a::u) v w).map _=some (min l r) ↔ _
              rw [min_comm,e]; change r≤l ∧ _ ↔ _
              by_cases h : l≤r <;> by_cases g : r≤l <;> simp [U,V,L,R,h,g,wm]
        change (winners p (a::u) (b::v) (min l r)).card=_; rw [eq,card_union_of_disjoint dis]
        have cL : L.card=(table a u (b::v)).2 :=
          (card_image_of_injective _ List.cons_injective).trans lc
        have cR : R.card=(table b (a::u) v).2 :=
          (card_image_of_injective _ List.cons_injective).trans rc
        change U.card+V.card=(if l≤r then _ else 0)+(if r≤l then _ else 0)
        by_cases h : l≤r <;> by_cases g : r≤l <;> simp [U,V,h,g,cL,cR]
  obtain ⟨lo,sz⟩ := core p x y; exact ⟨lo,_,wm p x y _,sz⟩

end QueueWeave
