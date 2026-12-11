/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Fibers of the interleaving-schedule map -/

@[expose] public section
namespace ShuffleFibers

/-- **List all shuffle outputs, retaining one occurrence for each choice schedule.**
The inputs are ordered lists. Prepending the left head and prepending the right head
are different choices even when their letters coincide. After either input empties the
rest of the schedule is forced.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
This unfolds the lecture's recursive shuffle choices with multiplicity. -/
def outputs {A : Type*} : List A → List A → List (List A)
  | [],y => [y] | x::xs,[] => [x::xs]
  | x::xs,y::ys => (outputs xs (y::ys)).map (x::·) ++ (outputs (x::xs) ys).map (y::·)
termination_by x y => x.length+y.length

/-- **Count the choice schedules spelling one prescribed target word.**
At unequal heads at most one branch can match the requested letter; at identical heads
both continuations must be counted. This recurrence avoids enumerating the whole list
of output words and distinguishes absence from a collision of schedules.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The exercise defines shuffles by eligible head choices; the count is derived here. -/
def ways {A : Type*} [DecidableEq A] : List A → List A → List A → Nat
  | [],y,w => if y=w then 1 else 0
  | x::xs,[],w => if x::xs=w then 1 else 0
  | _::_,_::_,[] => 0
  | x::xs,y::ys,a::w => (if a=x then ways xs (y::ys) w else 0)+
                         (if a=y then ways (x::xs) ys w else 0)

/-- **The shuffle count is an exact fiber size with a sharp binomial upper bound.**
For inputs of lengths $m,n$, there are exactly $\binom{m+n}{m}$ source-choice schedules.
A target's recurrence value is its multiplicity in the output list. On two constant words
with the same letter every schedule yields the same target, attaining the full total.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 25, p. 15, <https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>.
The lecture describes possible interleavings, not a count of their realizations. The binomial
schedule total and its sharp one-output collision are proved here. -/
theorem fibers {A : Type*} [DecidableEq A] (x y w : List A) (a : A) (m n : Nat) :
    ways x y w=(outputs x y).count w ∧ (outputs x y).length=(x.length+y.length).choose x.length ∧
    ways (List.replicate m a) (List.replicate n a) (List.replicate (m+n) a)=(m+n).choose m := by
  have consCount (s : List (List A)) (v : List A) (b c : A) :
      ((s.map (b::·)).count (c::v))=(if c=b then s.count v else 0) := by
    induction s with
    | nil => simp
    | cons h t ih => by_cases e : c=b <;> by_cases f : v=h <;> simp_all [eq_comm]
  have count (u v t : List A) : ways u v t=(outputs u v).count t := by
    induction u generalizing v t with
    | nil => by_cases h : v=t <;> simp_all [ways,outputs]
    | cons b u iu => induction v generalizing t with
      | nil =>
        by_cases h : b::u=t
        · subst t; simp [ways,outputs]
        · simp [ways,outputs,h]
      | cons c v iv => cases t with
        | nil =>
          have no (s : List (List A)) (d : A) : (s.map (d::·)).count []=0 := by
            induction s with | nil => rfl | cons t s ih => simp [ih]
          simp [ways,outputs,no]
        | cons z t => simp [ways,outputs,consCount,iu,iv]
  have total (u v : List A) : (outputs u v).length=(u.length+v.length).choose u.length := by
    induction u generalizing v with
    | nil => simp [outputs]
    | cons b u iu => induction v with
      | nil => simp [outputs]
      | cons c v iv =>
        simp only [outputs,List.length_append,List.length_map,iu,iv,List.length_cons,Nat.succ_add]
        exact (Nat.choose_succ_succ _ _).symm
  have flat (i j : Nat) : ways (List.replicate i a) (List.replicate j a)
      (List.replicate (i+j) a)=(i+j).choose i := by
    induction i generalizing j with
    | zero => simp [ways]
    | succ i ih => induction j with
      | zero => simp [ways,List.replicate_succ]
      | succ j ij =>
        have h := congrArg₂ (·+·) (ih (j+1)) ij
        rw [Nat.succ_add,Nat.add_succ,Nat.choose_succ_succ]
        simp only [Nat.succ_add,Nat.add_succ,List.replicate_succ] at h ⊢
        simpa only [ways,ite_true] using h
  exact ⟨count ..,total ..,flat ..⟩

end ShuffleFibers
