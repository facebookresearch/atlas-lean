/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.List.Count
import Mathlib.Tactic

/-! # Visit multiplicities under successive computation-tree depth caps -/

@[expose] public section
namespace DepthVisits
open Finset

/-- **A level lists the configurations at one exact path length from a forest of roots.**
Successors are finite ordered lists. Distinct paths are distinct occurrences, including
when they end in the same configuration.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 9, §9.4, Theorem 1 and breadth-first simulation, pp. 2–3,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The source
describes breadth-first computation-tree exploration. Defined here. -/
def level {Q : Type*} (next : Q → List Q) (roots : List Q) : Nat → List Q
  | 0 => roots | n+1 => level next (roots.flatMap next) n

/-- **A full capped pass visits the root and explores its children in depth-first order.**
At the cap the current node is visited but its children are not. There is no early exit
or duplicate suppression.

Source: R. E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
Artificial Intelligence 27 (1985), 97–109, §4, p. 100, which restarts depth-limited depth-first
passes with cutoffs one, two, three, and so on. See also J. Erickson, Models of Computation,
Fall 2016 lecture, compilation updated 28 December 2018, Lecture 9, §9.4–§9.5, pp. 2–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
def pass {Q : Type*} (next : Q → List Q) : Nat → Q → List Q
  | 0,q => [q] | k+1,q => q::(next q).flatMap (pass next k)

/-- **At cap $N$, previous full passes count depth-$d$ nodes with multiplicity $N+1-d$.**
For any finitely branching successor rule, finite initial forest and target state, this
counts one visit for each path and each budget containing its endpoint. For a Boolean
acceptance predicate, the first budget admitting an accepting visit is also the first
accepting level. This does not charge tape-level simulation steps.

Source: R. E. Korf, *Depth-first iterative-deepening: an optimal admissible tree search*,
Artificial Intelligence 27 (1985), 97–109, §4, proof of Theorem 4.2, pp. 100–101 (per-depth
generation counts and the shortest-solution property). Its iterations start at cutoff one,
while the passes here start at cap zero, so the root is counted once more. See also
J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December 2018,
Lecture 9, §9.4–§9.5, pp. 2–4,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. -/
theorem rounds {Q : Type*} [DecidableEq Q] (next : Q → List Q) (roots : List Q)
    (target : Q) (ok : Q → Bool) (N : Nat) :
    let P := fun n => roots.flatMap (pass next n)
    (((List.range (N+1)).flatMap P).count target=
      ∑ d ∈ range (N+1), (N+1-d)*(level next roots d).count target) ∧
    ((P N).any ok ↔ ∃ d≤N, (level next roots d).any ok) := by
  have step (R : List Q) (n : Nat) : (R.flatMap (pass next (n+1))).count target=
      R.count target+((R.flatMap next).flatMap (pass next n)).count target := by
    induction R with
    | nil => simp
    | cons q R ih => simp only [List.flatMap_cons,List.flatMap_append,List.count_append,
        List.count_cons,ih]; rw [pass,List.count_cons]; omega
  have single (R : List Q) (n : Nat) : (R.flatMap (pass next n)).count target=
      ∑ d ∈ range (n+1), (level next R d).count target := by
    induction n generalizing R with
    | zero => simp [pass,level]
    | succ n ih => rw [step,ih]; conv_rhs => rw [sum_range_succ']; simp only [level]
                   omega
  have atLevel (R : List Q) (n : Nat) : (R.flatMap (pass next n)).any ok ↔
      ∃ d≤n, (level next R d).any ok := by
    induction n generalizing R with
    | zero => simp [level,pass]
    | succ n ih =>
      have s : (R.flatMap (pass next (n+1))).any ok ↔
          R.any ok ∨ ((R.flatMap next).flatMap (pass next n)).any ok := by
        simp [List.any_eq_true,pass]; grind
      rw [s,ih]; constructor
      · rintro (h|⟨d,le,h⟩)
        · exact ⟨0,by omega,h⟩
        · exact ⟨d+1,by omega,h⟩
      · rintro ⟨d,le,h⟩; cases d with
        | zero => exact Or.inl h
        | succ d => exact Or.inr ⟨d,by omega,h⟩
  intro P; refine ⟨?_,atLevel ..⟩; induction N with
  | zero => simp [P,pass,level]
  | succ N ih =>
    rw [List.range_succ,List.flatMap_append,List.count_append,ih]; simp only [List.flatMap_cons,
      List.flatMap_nil,List.append_nil,P,single]; rw [Finset.sum_range_succ _ (N+1)]
    rw [Finset.sum_range_succ _ (N+1)]; simp only [Nat.add_sub_cancel_left,one_mul]
    let a (d : Nat) := (level next roots d).count target
    have hsum : (∑ d ∈ range (N+1), (N+1+1-d)*a d)=
        (∑ d ∈ range (N+1), (N+1-d)*a d)+∑ d ∈ range (N+1), a d := by
      rw [←sum_add_distrib]; apply sum_congr rfl; intro d hd
      have le : d≤N := by simpa using hd
      rw [show N+1+1-d=(N+1-d)+1 by omega,Nat.add_mul,one_mul]
    dsimp [a] at hsum; omega

end DepthVisits
