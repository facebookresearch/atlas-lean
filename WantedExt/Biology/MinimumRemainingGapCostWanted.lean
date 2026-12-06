/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.List.Chain
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Bounds.Defs

/-! # Minimum remaining gap cost for partial order alignment -/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.MinimumRemainingGapCostWanted

/-- Edge lengths of walks from `v` to the termination sentinel. -/
def terminationPathLengths {V : Type*} (G : Digraph V) (terminal v : V) : Set ℕ :=
  {d | ∃ tail : List V,
    (v :: tail).IsChain G.Adj ∧ (v :: tail).getLast? = some terminal ∧ tail.length = d}

/-- The interval distance from the remaining query length to the possible reference lengths. -/
def minimumRemainingIndels {V : Type*} [DecidableEq V] (terminal : V)
    (dmin dmax : V → ℕ) (m : ℕ) (v : V) (i : ℕ) : ℕ :=
  if v = terminal then m - i
  else
    let l := m - i
    let a := dmin v - 1
    let b := dmax v - 1
    if b < l then l - b else if l < a then a - l else 0

def remainingGapHeuristic {V : Type*} [DecidableEq V] (terminal : V)
    (dmin dmax : V → ℕ) (Qlength : ℕ) (gapCost : ℝ) (v : V) (i : ℕ) : ℝ :=
  (minimumRemainingIndels terminal dmin dmax Qlength v i : ℝ) * gapCost

/-- Alignment transitions; entering the characterless terminal sentinel consumes no query. -/
def AlignmentStep {V α : Type*} (G : Digraph V) (terminal : V) (Q : List α)
    (source target : V × ℕ) : Prop :=
  source.2 ≤ Q.length ∧ target.2 ≤ Q.length ∧
    ((source.1 = target.1 ∧ target.2 = source.2 + 1) ∨
      (G.Adj source.1 target.1 ∧
        ((target.1 = terminal ∧ target.2 = source.2) ∨
          (target.1 ≠ terminal ∧
            (target.2 = source.2 ∨ target.2 = source.2 + 1)))))

/-- Linear costs: zero for a match or sentinel transition, and one penalty per gap character. -/
def alignmentStepCost {V α : Type*} [DecidableEq V] [DecidableEq α]
    (terminal : V) (label : V → Option α) (Q : List α) (mismatchCost gapCost : ℝ)
    (source target : V × ℕ) : ℝ :=
  if source.1 = target.1 then gapCost
  else if target.1 = terminal then 0
  else if source.2 = target.2 then gapCost
  else if label target.1 = Q[source.2]? then 0 else mismatchCost

def completionCost {V α : Type*} [DecidableEq V] [DecidableEq α]
    (terminal : V) (label : V → Option α) (Q : List α) (mismatchCost gapCost : ℝ)
    (states : List (V × ℕ)) : ℝ :=
  ((states.zip states.tail).map fun edge =>
    alignmentStepCost terminal label Q mismatchCost gapCost edge.1 edge.2).sum

/-- For a finite character-labelled DAG with distinct characterless start and termination
sentinels, the minimum remaining gap cost is admissible: it is at most the cost of every
completion alignment, and is zero at the goal. Query indices are at most the query length.
The shortest and longest termination distances are attained edge-length extrema, so their
path sets are nonempty. Subtracting one at nonterminal vertices excludes the final sentinel;
at termination the remaining query is completed entirely by insertions. Mismatch and gap
penalties are arbitrary nonnegative real numbers, with zero match cost. The interval bound
need not be attained by a completion when reference path lengths have holes.

This is the admissibility property used by A* for optimal partial order alignment.

Source: L. R. van Dijk, A. L. Manson, A. M. Earl, K. V. Garimella and T. Abeel,
"Fast and exact gap-affine partial order alignment with POASTA", Bioinformatics (2024),
btae757, Sections 2.1–2.4, Definition 1 and Lemma 1,
https://doi.org/10.1093/bioinformatics/btae757. -/
public theorem_wanted remainingGapHeuristic_admissible
    {V α : Type*} [Fintype V] [DecidableEq V] [DecidableEq α]
    (G : Digraph V) (start terminal : V) (label : V → Option α)
    (hsentinels : start ≠ terminal)
    (hlabels : ∀ v, label v = none ↔ v = start ∨ v = terminal)
    (hstart : ∀ v, ¬ G.Adj v start)
    (hterminal : ∀ v, ¬ G.Adj terminal v)
    (hdag : ∀ v, ¬ Relation.TransGen G.Adj v v)
    (dmin dmax : V → ℕ)
    (hmin : ∀ v, IsLeast (terminationPathLengths G terminal v) (dmin v))
    (hmax : ∀ v, IsGreatest (terminationPathLengths G terminal v) (dmax v))
    (Q : List α) (mismatchCost gapCost : ℝ)
    (hmismatch : 0 ≤ mismatchCost) (hgap : 0 ≤ gapCost) :
    remainingGapHeuristic terminal dmin dmax Q.length gapCost terminal Q.length = 0 ∧
      ∀ (v : V) (i : ℕ) (tail : List (V × ℕ))
        (hi : i ≤ Q.length)
        (htrace : ((v, i) :: tail).IsChain (AlignmentStep G terminal Q))
        (hend : ((v, i) :: tail).getLast? = some (terminal, Q.length)),
        remainingGapHeuristic terminal dmin dmax Q.length gapCost v i ≤
          completionCost terminal label Q mismatchCost gapCost ((v, i) :: tail)

end WantedExt.Biology.MinimumRemainingGapCostWanted
