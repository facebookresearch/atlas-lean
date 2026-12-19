/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Parsing a recursively framed binary language -/

@[expose] public section
namespace FramedBranches

/-- **Words built from an empty leaf or a framed pair of subwords.**
A branch with words $x$ and $y$ emits 0, then $x$, then 1, then $y$, then 0. Membership
means a finite construction from these rules; a mere count constraint is not sufficient.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Recursively Defined Sets, Exercise 20(a–c), p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This is the
recursively defined set in the second exercise numbered 20 on p. 13. -/
inductive Generates : List Bool → Prop
  | leaf : Generates []
  | fork {x y} : Generates x → Generates y → Generates (false :: (x ++ true :: (y ++ [false])))

private def splits : List Bool → List (List Bool × List Bool)
  | [] => [([],[])]
  | a :: w => ([],a::w) :: (splits w).map fun p => (a::p.1,p.2)

private theorem splitting (w x y : List Bool) : (x,y) ∈ splits w ↔ w = x ++ y := by
  induction w generalizing x with
  | nil => simp [splits,eq_comm]
  | cons a w ih => cases x <;> simp [splits,Prod.exists,ih, List.cons.injEq,eq_comm,and_comm]

private def candidates (w : List Bool) : List (List Bool × List Bool) :=
  (splits w).filterMap fun (x,z) => match z with
    | true :: ys => if ys.getLast? = some false then some (x,ys.dropLast) else none
    | _ => none

private theorem choices (w x y : List Bool) :
    (x,y) ∈ candidates w ↔ w = x ++ true :: (y ++ [false]) := by
  constructor
  · intro h; obtain ⟨⟨u,z⟩,sp,hz⟩ := List.mem_filterMap.mp h
    have eq := (splitting _ _ _).1 sp; cases z with
    | nil => contradiction
    | cons b ys => cases b with
      | false => contradiction
      | true =>
        change (if ys.getLast? = some false then some (u,ys.dropLast) else none) = some (x,y) at hz
        split at hz
        · rename_i hl
          cases hz; rw [eq,List.dropLast_append_getLast? false hl]
        · contradiction
  · rintro rfl; apply List.mem_filterMap.mpr
    refine ⟨(x,true :: (y ++ [false])),(splitting _ _ _).2 rfl,?_⟩
    simp [List.getLast?_append]

/-- **Try all internal separator positions at bounded depth.**
An empty word succeeds with any fuel. A nonempty word needs a leading zero, a final zero,
and an internal one that separates two recursive successes. Fuel decreases along both
branches; a zero budget rejects nonempty words.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Recursively Defined Sets, Exercise 20(a–c), p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The decision
procedure is supplied here for the exercise's generating rules. -/
@[no_expose] def parse : Nat → List Bool → Bool
  | _, [] => true
  | 0, _::_ => false
  | _+1, true::_ => false
  | k+1, false::w => (candidates w).any fun p => parse k p.1 && parse k p.2

private theorem safe (k : Nat) (w : List Bool) (h : parse k w = true) : Generates w := by
  induction k generalizing w with
  | zero => cases w with | nil => exact .leaf | cons b w => contradiction
  | succ k ih => cases w with
    | nil => exact .leaf
    | cons b w => cases b with
      | true => contradiction
      | false =>
        obtain ⟨⟨x,y⟩,good,p⟩ := List.any_eq_true.mp h
        obtain ⟨hx,hy⟩ := Bool.and_eq_true_iff.mp p
        rw [(choices _ _ _).1 good]; exact .fork (ih _ hx) (ih _ hy)

private theorem enough {w : List Bool} (h : Generates w) : ∀ k ≥ w.length, parse k w = true := by
  induction h with
  | leaf => intro k _; cases k <;> rfl
  | @fork x y _ _ ih jh =>
    intro k hk; cases k with
    | zero => simp at hk
    | succ k =>
      apply List.any_eq_true.mpr; refine ⟨(x,y),(choices _ _ _).2 rfl,?_⟩
      simp only [List.length_cons,List.length_append] at hk
      exact Bool.and_eq_true_iff.mpr ⟨ih k (by omega),jh k (by omega)⟩

/-- **Length fuel decides the framed language and every success has twice as many zeros.**
For every input, using its length as the recursion budget succeeds exactly on generated
words. Any generated word has two zeros per one, but this necessary condition alone does
not imply membership.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Recursively Defined Sets, Exercise 20(a–c), p. 13,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The counting
invariant is requested in the exercise. The verified parser and its length budget are provided
here. -/
theorem specification (w : List Bool) : (parse w.length w = true ↔ Generates w) ∧
    (Generates w → w.count false = 2*w.count true) := by
  refine ⟨⟨safe _ _,fun h => enough h _ le_rfl⟩,?_⟩
  intro h; induction h with
  | leaf => rfl
  | fork _ _ ih jh => simp [List.count_append] at *; omega

end FramedBranches
