/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Sort
import Mathlib.Tactic

/-! # Ordering independent half-tape motion macros to minimize initial headroom -/

@[expose] public section
namespace MacroReserve

/-- **A macro moves left by its first count and then right by its second count.**
An attempt to move left of cell zero fails rather than remaining at zero. The moves
of distinct macros can be reordered as entire units, not interleaved.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture gives
unit head movements. Defined here. -/
abbrev Job := Nat × Nat

/-- **Replay fails on a left block that does not fit the current address.**
Otherwise the completed macro subtracts its requirement and adds its refund.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text describes
tape addresses and moves. Defined here. -/
def replay : List Job → Nat → Option Nat
  | [],h => some h | (a,b)::s,h => if a≤h then replay s (h-a+b) else none

/-- **The backward reserve is the least starting address sufficient for a finishing target.**
For an empty schedule it is just that target.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source gives
the one-dimensional tape setting. Defined here. -/
def reserve : List Job → Nat → Nat
  | [],t => t | (a,b)::s,t => a+(reserve s t-b)

/-- **Nonlosing macros precede losing ones, with a different order inside each group.**
The nonlosing group uses increasing requirement; the losing group uses decreasing refund.
Ties may be taken in either order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The text supplies
the head-motion setting. Defined here. -/
def before (a b : Job) : Bool := if a.1≤a.2 then decide (b.2<b.1 ∨ a.1≤b.1)
  else decide (b.2<b.1 ∧ b.2≤a.2)

/-- **Sorting once minimizes the necessary starting headroom for every finishing target.**
For any order the backward reserve is an exact feasibility threshold, with no failure at
equality. For every permutation of the same independent macro multiset, the sorted
order's threshold is no larger, including when the finishing reserve is positive.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.2, head movement, p. 3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
specifies the elementary tape motions. Proved here. -/
theorem optimum (s : List Job) :
    (∀ order h t,(∃ z,replay order h=some z ∧ t≤z) ↔ reserve order t≤h) ∧
    (s.mergeSort before).Perm s ∧
    ∀ v,s.Perm v → ∀ t,reserve (s.mergeSort before) t≤reserve v t := by
  have swap {a b : Job} (h : before a b) (s : List Job) (t : Nat) :
      reserve (a::b::s) t≤reserve (b::a::s) t := by
    rcases a with ⟨p,q⟩; rcases b with ⟨r,u⟩; simp only [before] at h
    split at h <;> simp_all [reserve] <;> omega
  have move (a : Job) (l r : List Job) (t : Nat) (all : ∀ x ∈ l,before a x) :
      reserve (a::(l++r)) t≤reserve (l++a::r) t := by
    induction l with
    | nil => rfl
    | cons b l ih =>
      have start := swap (all b (by simp)) (l++r) t
      have h := ih (fun x m => all x (by simp [m])); rcases b with ⟨p,q⟩
      change reserve (a::(p,q)::(l++r)) t≤p+(reserve (l++a::r) t-q)
      exact start.trans (by change p+(reserve (a::(l++r)) t-q)≤_; omega)
  have minimal (xs ys : List Job) (sorted : xs.Pairwise (fun a b => before a b=true))
      (perm : xs.Perm ys) (t : Nat) : reserve xs t≤reserve ys t := by
    induction xs generalizing ys with
    | nil => have e := perm.length_eq; cases ys <;> simp_all [reserve]
    | cons a xs ih =>
      have mem := perm.mem_iff.mp List.mem_cons_self; obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp mem
      have tail := (perm.trans List.perm_middle).cons_inv
      have h := List.pairwise_cons.mp sorted
      have lower := ih _ h.2 tail
      have bring := move a l r t (fun x m => h.1 _ (tail.mem_iff.mpr (List.mem_append_left _ m)))
      apply le_trans _ bring; rcases a with ⟨p,q⟩; simp only [reserve]; omega
  have trans (a b c : Job) (h : before a b) (g : before b c) : before a c := by
    by_cases x : a.1≤a.2 <;> by_cases y : b.1≤b.2 <;>
      simp only [before,ite_eq_left,x,y,ite_false,decide_eq_true_eq] at h g ⊢ <;>
      omega
  have tot (a b : Job) : (before a b || before b a)=true := by
    by_cases x : a.1≤a.2 <;> by_cases y : b.1≤b.2 <;>
      simp only [before,x,y,ite_true,ite_false,Bool.or_eq_true,decide_eq_true_eq] <;> omega
  refine ⟨?_,List.mergeSort_perm ..,fun v h t => minimal _ _ (List.pairwise_mergeSort trans tot s)
    ((List.mergeSort_perm ..).trans h) t⟩
  intro order h t; induction order generalizing h with
  | nil => simp [replay,reserve]
  | cons j s ih => rcases j with ⟨a,b⟩; simp only [replay,reserve]; by_cases fit : a≤h
                   · rw [ite_eq_left fit,ih]; omega
                   · simp [fit]; omega

end MacroReserve
