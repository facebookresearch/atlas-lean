/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Basic
import Mathlib.Tactic

/-! # Prefix ranks in acyclic directories of concatenations -/

@[expose] public section
namespace WordDirectory

/-- **Append one literal or the concatenation of two previously defined directory entries.**
Earlier entries are indexed from newest to oldest. An out-of-range index stands for the
empty word; this total convention is shared by both interpretations and is not required
of well-formed programs. A register may be used twice by the same instruction.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, recursive word duplication, p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This generalizes
repeated use of a recursively defined inner word in the exercise. -/
inductive Rule (A : Type*) where
  | lit (a : A) | cat (i j : Nat)
  deriving DecidableEq, Repr

/-- **Interpret one rule by actually building its word.**
The result is placed at index zero. This provides reference semantics but need not be
used to answer any query on the summarized program.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, recursive word duplication, p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The reference uses
ordinary concatenation as in the recursive word example. -/
def expand {A : Type*} (old : List (List A)) (r : Rule A) : List (List A) :=
  (match r with | .lit a => [a] | .cat i j => old[i]?.getD [] ++ old[j]?.getD []) :: old

/-- **Compute length, total target count and a prefix-rank query for the new register.**
At a concatenation, descend left if the requested prefix ends there. Otherwise add the
entire left count and query only the right remainder. When `env` holds the summaries of the
earlier words, as in `rankSpec`, queries beyond the expansion length return the full count.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, recursive word duplication, p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. These summaries and
the one-branch query rule are derived here for shared words. -/
def build {A : Type*} [DecidableEq A] (a : A) (env : List (Nat × Nat × (Nat → Nat))) (r : Rule A) :=
  (match r with
   | .lit b => (1,(decide (a=b)).toNat,fun k => if k=0 then 0 else (decide (a=b)).toNat)
   | .cat i j => let (n,c,f) := env[i]?.getD (0,0,fun _ => 0)
                 let (m,d,g) := env[j]?.getD (0,0,fun _ => 0)
                 (n+m,c+d,fun k => if k≤n then f k else c+g (k-n))) :: env

/-- **Every register's summary answers every prefix query exactly as full expansion would.**
For any finite sequence of literal and concatenation instructions, the final directory is
pointwise the map of length, target occurrence count and prefix count on expanded words.
The prefix function is compared at all indices, including zero, the child boundary and
out-of-range queries. This does not count low-level lookup costs.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 1,
Exercise 17, recursive word duplication, p. 12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise
studies an exponentially expanded recursive word. This theorem concerns arbitrary acyclic
concatenation references and counts rather than individual addresses. -/
theorem rankSpec {A : Type*} [DecidableEq A] (a : A) (ops : List (Rule A)) :
    let summary := fun w : List A => (w.length,w.count a,fun n => (w.take n).count a)
    ops.foldl (build a) []=(ops.foldl expand []).map summary := by
  intro summary
  have sim (s : List (Rule A)) (ws : List (List A)) :
      s.foldl (build a) (ws.map summary)=(s.foldl expand ws).map summary := by
    induction s generalizing ws with
    | nil => rfl
    | cons r s ih =>
      have get (i : Nat) : (ws.map summary)[i]?.getD (0,0,fun _ => 0)=summary (ws[i]?.getD []) := by
        simp only [List.getElem?_map]; cases e : ws[i]? <;> simp [summary]
      have step : build a (ws.map summary) r=(expand ws r).map summary := by
        cases r with
        | lit b =>
          by_cases e : a=b
          · subst b; suffices (fun (k : Nat) => if k=0 then 0 else 1)=
                (fun k => (([a] : List A).take k).count a) by
                simpa [build,expand,summary] using this
            funext n; cases n <;> simp
          · suffices (fun (_ : Nat) => 0)=(fun k => (([b] : List A).take k).count a) by
              simpa [build,expand,summary,e,Ne.symm e] using this
            funext n; cases n <;> simp [Ne.symm e]
        | cat i j =>
          simp only [build,get,expand,List.map_cons,summary,List.length_append,List.count_append]
          congr 3; funext n; by_cases h : n ≤ (ws[i]?.getD []).length
          · simp [h,List.take_append,Nat.sub_eq_zero_of_le h]
          · simp [h,List.take_append,List.take_of_length_le (by omega : (ws[i]?.getD []).length≤n)]
      simpa only [List.foldl_cons,step] using ih (expand ws r)
  exact sim ops []

end WordDirectory
