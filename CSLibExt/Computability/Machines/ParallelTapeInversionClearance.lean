/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Parallel adjacent-exchange clocks on a binary tape -/

@[expose] public section
namespace ParallelTape

/-- **The depth before a zero is the number of preceding ones.**
List zeros from right to left. A missing predecessor at the start of the tape has
depth zero. These depths are nonincreasing in the stored order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
tape cells. The depth display is local. Defined here. -/
def head : List Nat → Nat | [] => 0 | a::_ => a

/-- **A legal tick optionally advances each zero with a strictly shallower predecessor.**
An eligible zero has a one immediately on its left. Different eligible pairs are
disjoint, so every subset of the eligible exchanges is simultaneous. Testing uses
old rather than updated predecessor depths.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
local tape steps. The exchange relation is local. Defined here. -/
inductive Tick : List Nat → List Nat → Prop
  | nil : Tick [] []
  | cons {a b s t} : Tick s t → (b=a ∨ (head s<a ∧ b=a-1)) → Tick (a::s) (b::t)

/-- **The clearance clock accounts for both travel distance and waiting behind the previous zero.**

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
indexed tape positions. The clock recurrence is local. Defined here. -/
def clock : List Nat → Nat
  | [] => 0 | a::s => if a=0 then 0 else max a (clock s+1)

private def allMoves : List Nat → List Nat
    | [] => [] | a::s => (if head s<a then a-1 else a)::allMoves s

/-- **Clearing in a prescribed number of ticks is possible exactly above the clearance clock.**
A cleared tape retains all its zero occurrences at depth zero. Each tick may idle.
Updating every eligible position achieves the bound. The waiting term is needed even
for a single one followed by a long run of zeros, whose individual depths all equal one.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, addressed tape cells and local moves, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
supplies local tape moves. The optimal synchronous time is local. Proved here. -/
theorem minimum (s : List Nat) (ordered : s.IsChain (· ≥ ·)) (k : Nat) :
    let done' := fun v : List Nat => ∀ x ∈ v,x=0
    let steps : Nat → List Nat → Prop := fun t => Nat.rec done'
      (fun _ reach v => ∃ w,Tick v w ∧ reach w) t
    steps k s ↔ clock s ≤ k := by
  intro done' steps
  have le (s : List Nat) : head s ≤ clock s := by cases s <;> simp [head,clock]; split_ifs <;> omega
  have atZero (s : List Nat) (ord : s.IsChain (· ≥ ·)) : clock s=0 ↔ done' s := by
    induction s with
    | nil => simp [done',clock]
    | cons a s ih =>
      by_cases az : a=0
      · subst a; cases s with
        | nil => simp [clock,done']
        | cons b s => have bz := ord.rel; have rest := ih ord.tail
                      have z : b=0 := by omega
                      simp [clock,z] at rest ⊢; simpa [done',z] using rest
      · simp [clock,az,done']
  have tick (s : List Nat) : Tick s (allMoves s) := by
    induction s with
    | nil => exact .nil
    | cons a s ih => rw [allMoves]; apply Tick.cons ih; split_ifs <;> tauto
  have lower {s t} (m : Tick s t) : clock s ≤ clock t+1 := by
    induction m with
    | nil => decide
    | @cons a b s t sub h ih =>
      rcases h with rfl|⟨lt,rfl⟩
      · simp only [clock]; split_ifs <;> omega
      · have p := le s; by_cases one : a=1
        · have z : head s=0 := by omega
          by_cases empty : s=[]
          · subst s; simp [clock,one]
          · cases s with
            | nil => contradiction
            | cons j w => change j=0 at z; simp [clock,one,z]
        · simp only [clock]; split_ifs <;> omega
  have progress (s : List Nat) (ord : s.IsChain (· ≥ ·)) :
      (allMoves s).IsChain (· ≥ ·) ∧ clock (allMoves s)=clock s-1 := by
    induction s with
    | nil => exact ⟨.nil,rfl⟩
    | cons a s ih =>
      obtain ⟨sorted,fall⟩ := ih ord.tail
      have ha : head s ≤ a := by cases s with | nil => simp [head] | cons b w => exact ord.rel
      have out : head (allMoves s) ≤ head s := by
        cases s with
        | nil => rfl
        | cons b t => change (if head t<b then b-1 else b) ≤ b; split_ifs <;> omega
      have order' : (allMoves (a::s)).IsChain (· ≥ ·) := by
        rw [allMoves]; apply List.isChain_cons.mpr; refine ⟨?_,sorted⟩
        intro x m; cases h : allMoves s with
        | nil => simp [h] at m
        | cons j v => have e : j=x := by simpa [h] using m
                      rw [h] at out; change j ≤ head s at out; subst x; split_ifs <;> omega
      refine ⟨order',?_⟩; rw [allMoves,clock,clock,fall]
      have prev := le s
      have zero : head s=0 → clock s=0 := by cases s with
        | nil => simp [clock]
        | cons b w => simp [head,clock]
      by_cases z : head s<a <;> by_cases p : head s=0 <;> split_ifs <;> omega
  constructor
  · intro reach; induction k generalizing s with
    | zero => exact Nat.le_zero.mpr ((atZero _ ordered).2 reach)
    | succ k ih => obtain ⟨w,m,h⟩ := reach
                   have wo : w.IsChain (· ≥ ·) := by
                     clear ih h; induction m with
                     | nil => exact .nil
                     | @cons a b s t sub m ih =>
                       have tail' := ih ordered.tail; apply List.isChain_cons.mpr; refine ⟨?_,tail'⟩
                       intro x xm; cases sub with
                       | nil => simp at xm
                       | @cons i j s t sub mv =>
                         have eq : j=x := by simpa using xm
                         subst x; have o := ordered.rel; rcases m with rfl|⟨_,rfl⟩ <;>
                           rcases mv with rfl|⟨_,rfl⟩ <;> simp_all [head] <;> omega
                   exact (lower m).trans (Nat.succ_le_succ (ih _ wo h))
  · intro bound; induction k generalizing s with
    | zero => exact (atZero _ ordered).1 (Nat.le_zero.mp bound)
    | succ k ih => have h := progress _ ordered; exact ⟨_,tick s,ih _ h.1 (by omega)⟩

end ParallelTape
