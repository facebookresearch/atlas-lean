/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Max
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Tape layout costs for contiguous dirty runs -/

@[expose] public section
namespace FlushLayout
open Finset

/-- **A flush starts a new write exactly at a dirty block preceded by a clean position.**
The optional preceding block allows the same count on a suffix of the layout.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text gives
ordered tape cells. The writeback bill is local. Defined here. -/
def runs {I : Type*} [DecidableEq I] (S : Finset I) (p : Option I) : List I → Nat
  | [] => 0 | i::w => (if i ∈ S ∧ ¬(∃ j,p=some j ∧ j ∈ S) then 1 else 0)+runs S (some i) w

/-- **The adjacency gain counts batches in which both neighboring blocks are dirty.**
The left boundary has no gain. Repeated flush batches contribute repeatedly.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies tape positions. Co-dirty weights are local. Defined here. -/
def gain {I : Type*} [DecidableEq I] (jobs : List (Finset I)) (p : Option I) (i : I) :=
  jobs.countP (fun S => decide (i ∈ S ∧ ∃ j,p=some j ∧ j ∈ S))

/-- **The recurrence maximizes adjacency savings by choosing the next remaining block.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
ordered tape locations. The subset recurrence is local. Defined here. -/
def best {I : Type*} [DecidableEq I] (jobs : List (Finset I)) : Nat → Option I → Finset I → Nat
  | 0,_,_ => 0 | k+1,p,U => U.sup (fun i => gain jobs p i+best jobs k (some i) (U.erase i))

/-- **Minimum writebacks equal marked occurrences minus the maximum attainable adjacency score.**
Layouts are permutations of the given blocks. The best score is attained by the
subset recurrence; a layout ties precisely when it realizes that score. Batches may
repeat and may mention blocks outside the layout, which never get written here.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, indexed tape cells and unit moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
indexed cells. The layout criterion and construction are local. Proved here. -/
theorem optimize {I : Type*} [DecidableEq I] (jobs : List (Finset I)) (U : Finset I) :
    let score : Option I → List I → Nat := fun p w =>
      (w.zip ((p::w.map some).take w.length)).map (fun e => gain jobs e.2 e.1) |>.sum
    let bill := fun w => (jobs.map (fun S => runs S none w)).sum
    let raw := (jobs.map (fun S => (S ∩ U).card)).sum
    (∀ w,w.Nodup → w.toFinset=U → bill w+score none w=raw) ∧
      IsLeast {b | ∃ w,w.Nodup ∧ w.toFinset=U ∧ bill w=b} (raw-best jobs U.card none U) ∧
      ∀ w,w.Nodup → w.toFinset=U →
        (bill w=raw-best jobs U.card none U ↔ score none w=best jobs U.card none U) := by
  classical
  intro score bill raw
  have cons (p i w) : score p (i::w)=gain jobs p i+score (some i) w := rfl
  have rawFor (w : List I) (nd : w.Nodup) (S : Finset I) :
      w.countP (fun i => decide (i ∈ S))=(S ∩ w.toFinset).card := by
    induction w with
    | nil => simp
    | cons i w ih => obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
                     by_cases m : i ∈ S <;> simp [List.toFinset_cons,inter_insert_of_mem,
                       inter_insert_of_notMem,m,ih nd,show i ∉ S ∩ w.toFinset by simp [no]]
  have cost (w : List I) p : (jobs.map (fun S => runs S p w)).sum+score p w=
      (jobs.map (fun S => w.countP (fun i => decide (i ∈ S)))).sum := by
    induction w generalizing p with
    | nil => simp [score,runs]
    | cons i w ih =>
      have localCost (J : List (Finset I)) :
          (J.map (fun S => if i ∈ S ∧ ¬(∃ j,p=some j ∧ j ∈ S) then 1 else 0)).sum+gain J p i=
          J.countP (fun S => decide (i ∈ S)) := by
        induction J with
        | nil => rfl
        | cons S J h => cases p with
          | none => simp [gain] at *; split_ifs <;> simp_all; omega
          | some a => by_cases m : i ∈ S <;> by_cases prev : a ∈ S <;>
                      simp [gain,m,prev] at * <;> omega
      have rawCount (J : List (Finset I)) : J.countP (fun S => decide (i ∈ S))=
          (J.map (fun S => if i ∈ S then 1 else 0)).sum := by
        induction J with | nil => rfl | cons S J h => by_cases m : i ∈ S <;> simp [m,h,Nat.add_comm]
      simp only [runs,cons,List.countP_cons,List.sum_map_add]; have e := ih (some i)
      have v := localCost jobs; have c := rawCount jobs; simp only [decide_eq_true_eq] at *; omega
  have solve (V : Finset I) (p : Option I) :
      (∀ w,w.Nodup → w.toFinset=V → score p w ≤ best jobs V.card p V) ∧
        ∃ w : List I,w.Nodup ∧ w.toFinset=V ∧ score p w=best jobs V.card p V := by
    induction V using Finset.strongInductionOn generalizing p with | _ V rec =>
      by_cases empty : V=∅
      · subst V; exact ⟨fun w _ eq => by cases w <;> simp_all [score,best],⟨[],by simp,rfl,rfl⟩⟩
      have ne := nonempty_iff_ne_empty.mpr empty
      have card {i} (m : i ∈ V) : (V.erase i).card+1=V.card := by
        rw [card_erase_of_mem m]; have := card_pos.mpr ne; omega
      have bv {i} (m : i ∈ V) : best jobs V.card p V=
          V.sup (fun j => gain jobs p j+best jobs (V.card-1) (some j) (V.erase j)) := by
        have pos := card_pos.mpr ne; nth_rw 1 [show V.card=V.card-1+1 by omega]; rfl
      constructor
      · rintro (_|⟨i,w⟩) nd eq
        · exact (empty eq.symm).elim
        · have m : i ∈ V := eq ▸ by simp
          have rem : w.toFinset=V.erase i := by
            rw [←eq,List.toFinset_cons,erase_insert (by simpa using (List.nodup_cons.mp nd).1)]
          have h := (rec (V.erase i) (erase_ssubset m) (some i)).1 w (List.nodup_cons.mp nd).2 rem
          rw [card_erase_of_mem m] at h; rw [cons,bv m]
          exact (Nat.add_le_add_left h _).trans
            (Finset.le_sup (f:=fun j => gain jobs p j+best jobs (V.card-1) (some j) (V.erase j)) m)
      · obtain ⟨i,m,win⟩ := exists_max_image V
          (fun i => gain jobs p i+best jobs (V.card-1) (some i) (V.erase i)) ne
        obtain ⟨w,nd,eq,att⟩ := (rec _ (erase_ssubset m) (some i)).2
        have no : i ∉ w := fun im => notMem_erase _ _ (eq ▸ List.mem_toFinset.mpr im)
        refine ⟨i::w,List.nodup_cons.mpr ⟨no,nd⟩,
          by simp [eq,insert_erase m],?_⟩
        rw [cons,att,card_erase_of_mem m,bv m]
        exact le_antisymm
          (Finset.le_sup (f:=fun j => gain jobs p j+best jobs (V.card-1) (some j) (V.erase j)) m)
          (Finset.sup_le win)
  have ledger (w : List I) (nd : w.Nodup) (eq : w.toFinset=U) : bill w+score none w=raw := by
    simpa only [bill,raw,←eq,←rawFor w nd] using cost w none
  obtain ⟨bound,w,nd,eq,hit⟩ := solve U none; have nw := ledger w nd eq
  refine ⟨ledger,⟨⟨w,nd,eq,by omega⟩,?_⟩,?_⟩
  · rintro b ⟨v,nv,ev,rfl⟩; have a := bound v nv ev; have c := ledger v nv ev; omega
  · intro v nv ev; have a := bound v nv ev; have c := ledger v nv ev; omega

end FlushLayout
