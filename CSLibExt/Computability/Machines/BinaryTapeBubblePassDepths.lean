/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic

/-! # Progress under repeated binary tape comparison sweeps -/

@[expose] public section
namespace BubbleTape

/-- **A scan writes the smaller of the carried and next bits, carrying the larger.**
The second coordinate counts exchanges of a one followed by a zero, not all comparisons.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, adjacent tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies neighboring cells and head motion. This pass is local. Defined here. -/
def scan (x : Bool) : List Bool → List Bool × Nat
  | [] => ([x],0)
  | b::w => let (out,k) := scan (x || b) w
            ((x && b)::out,k+(if x && !b then 1 else 0))

/-- **A complete pass starts at the first cell; an empty tape has no comparisons.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, adjacent tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source supplies
tape cells. The comparison schedule is local. Defined here. -/
def pass : List Bool → List Bool × Nat
  | [] => ([],0) | x::w => scan x w

/-- **The depth of a zero is its number of preceding ones, recorded in order of the zeros.**
The list can be empty. Its sum counts the one-before-zero pairs of the tape.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, adjacent tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies indexed cells. The profile is local. Defined here. -/
def depths : List Bool → List Nat
  | [] => [] | false::w => 0::depths w | true::w => (depths w).map Nat.succ

/-- **After $r$ passes each zero has crossed the smaller of $r$ and its original depth.**
The cumulative exchange count is the sum of these displacements, and the first sorted
pass count is the largest depth (zero on an empty profile). Sorted means that all
zeros precede all ones, not that a further pass was run to check this fact.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, adjacent tape cells and head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the tape model. The trajectory and pass threshold are local. Proved here. -/
theorem trajectory (w : List Bool) (r : Nat) :
    let go := fun v => (pass v).1; let now := go^[r] w
    depths now=(depths w).map (fun k => k-r) ∧
      (∑ j ∈ Finset.range r,(pass (go^[j] w)).2)=((depths w).map (min r)).sum ∧
      (now.Pairwise (fun a b => a=false ∨ b=true) ↔ (depths w).foldr max 0 ≤ r) := by
  intro go now
  have carry (v : List Bool) : scan true v=(v++[true],v.count false) := by
    induction v with | nil => rfl | cons b v ih => cases b <;> simp [scan,ih]
  have endBit (v : List Bool) : depths (v++[true])=depths v := by
    induction v with | nil => rfl | cons b v ih => cases b <;> simp [depths,ih]
  have len (v : List Bool) : (depths v).length=v.count false := by
    induction v with | nil => rfl | cons b v ih => cases b <;> simp [depths,ih]
  have left (v : List Bool) : pass (false::v)=(false::(pass v).1,(pass v).2) := by
    cases v with | nil => rfl | cons b v => cases b <;> simp [pass,scan]
  have step (v : List Bool) : depths (go v)=(depths v).map (fun k => k-1) ∧
      (pass v).2=((depths v).map (fun k => min 1 k)).sum := by
    induction v with
    | nil => exact ⟨rfl,rfl⟩
    | cons b v ih => cases b
                     · simpa [go,left,depths] using ih
                     · simp [go,pass,carry,endBit,depths,List.map_map,Function.comp_def,len]
  have trace (j) : depths (go^[j] w)=(depths w).map (fun k => k-j) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',(step _).1,ih,List.map_map]
                   apply List.map_congr_left; intro k _; dsimp; omega
  have first (v : List Bool) : v.Pairwise (fun a b => a=false ∨ b=true) ↔
      ∀ k ∈ depths v,k=0 := by
    induction v with
    | nil => simp [depths]
    | cons b v ih =>
      cases b with
      | false => simpa [List.pairwise_cons,depths] using ih
      | true =>
        have empty : depths v=[] ↔ ∀ b ∈ v,b=true := by
          rw [←List.length_eq_zero_iff,len,List.count_eq_zero]; constructor
          · intro h b m; cases b <;> simp_all
          · intro h m; exact Bool.noConfusion (h false m)
        simp only [List.pairwise_cons,Bool.true_eq_false,false_or,depths,List.mem_map]
        constructor
        · rintro ⟨all',_⟩; simp [(empty.2 all')]
        · intro h
          have z : depths v=[] := by
            by_contra ne; obtain ⟨k,m⟩ := List.exists_mem_of_ne_nil _ ne
            have e := h (k+1) ⟨k,m,rfl⟩; omega
          exact ⟨empty.1 z,ih.2 (by simp [z])⟩
  refine ⟨trace r,?_,?_⟩
  · induction r with
    | zero =>
      have z (l : List Nat) : (l.map (min 0)).sum=0 := by
        induction l with | nil => rfl | cons a l ih => simp [ih]
      simp [z]
    | succ r ih => rw [Finset.sum_range_succ,ih,(step _).2,trace,List.map_map,←List.sum_map_add]
                   congr 1; apply List.map_congr_left; intro i _; dsimp; omega
  · rw [first,show depths now=(depths w).map (fun k => k-r) from trace r]
    have mx (xs : List Nat) : xs.foldr max 0 ≤ r ↔ ∀ k ∈ xs,k ≤ r := by
      induction xs with | nil => simp | cons x xs ih => simp [ih]
    rw [mx]; simp only [List.forall_mem_map,Nat.sub_eq_zero_iff_le]

end BubbleTape
