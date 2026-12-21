/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Data.List.Rotate
import Mathlib.Tactic

/-! # Reading the verdict at every cut of a circular word -/

@[expose] public section
namespace RotateTable

/-- **Compute the full transition action and start-state results at all suffixes.**
Prepending a letter precomposes the current action by a single transition. At the empty
suffix the start state has not moved. The suffix endpoints appear in increasing cut order.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def suffixes {A Q : Type*} (M : DFA A Q) : List A → (Q → Q) × List Q
  | [] => (id,[M.start])
  | a::w => let (g,qs) := suffixes M w
            (fun q => g (M.step q a),g (M.step M.start a)::qs)

/-- **Apply each prefix action to the endpoint computed for its complementary suffix.**
Given an input action $f$, a word $w$ and a list of states $qs$, entry $i$ of the output, for
$i<\min(|qs|,|w|+1)$, is the state reached from $f(qs_i)$ by reading the first $i$ letters of
$w$; the output stops at that bound. After consuming the next symbol the action is extended on
its output side.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def scan {A Q : Type*} (M : DFA A Q) : (Q → Q) → List A → List Q → List Q
  | _,_,[] => [] | f,[],q::_ => [f q]
  | f,a::w,q::qs => f q::scan M (fun x => M.step (f x) a) w qs

/-- **The paired passes compute the DFA endpoint of each rotated input in cut order.**
Take $f=\mathrm{id}$ and, as the state list, the table of start-state evaluations of the
suffixes $w_{\ge i}$ (the second component of `suffixes`). For a word of length $n$, entry $i$
of the scan, for $0\le i\le n$, is the endpoint of the DFA on the rotation that reads the
suffix $w_{\ge i}$ followed by the prefix $w_{<i}$; there is one cut when $n=0$. With decidable
membership in the accepting set, counting the accepting entries counts successful cut
positions, not distinct rotated strings. The exercise below asks about cyclic shifts of
languages; this ordered endpoint table and its count, for one fixed DFA and input, are derived
here.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 4,
Exercise 6(i), p. 18,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
theorem profile {A Q : Type*} (M : DFA A Q) [DecidablePred (· ∈ M.accept)] (w : List A) :
    let states := scan M id w (suffixes M w).2
    states=(List.range (w.length+1)).map (fun i => M.eval (w.rotate i)) ∧
      states.countP (fun q => decide (q ∈ M.accept))=
        (List.range (w.length+1)).countP (fun i => decide (M.eval (w.rotate i) ∈ M.accept)) := by
  have act (s : List A) : (suffixes M s).1=(fun q => M.evalFrom q s) := by
    induction s with | nil => rfl | cons a s ih => simp [suffixes,ih,DFA.evalFrom_cons]
  have law (s : List A) (f : Q → Q) : scan M f s (suffixes M s).2=
      (List.range (s.length+1)).map (fun i => M.evalFrom (f (M.eval (s.drop i))) (s.take i)) := by
    induction s generalizing f with
    | nil => simp [scan,suffixes,DFA.eval]
    | cons a s ih =>
      rw [List.length_cons,List.range_succ_eq_map]; simp [scan,suffixes,act,ih,List.map_map,
        Function.comp_def,DFA.eval,DFA.evalFrom_cons]
  intro states; have eq : states=(List.range (w.length+1)).map (fun i => M.eval (w.rotate i)) := by
    rw [show states=_ from law w id]; apply List.map_congr_left; intro i hi
    rw [List.rotate_eq_drop_append_take (by simpa using hi : i≤w.length)]
    exact (M.evalFrom_of_append ..).symm
  rw [eq]; simp [List.countP_map,Function.comp_def]

end RotateTable
