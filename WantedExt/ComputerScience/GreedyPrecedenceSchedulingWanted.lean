/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.Approximation.ListScheduling
public import CSLibExt.Algorithms.Lean.Parallel.Brent
public import Mathlib.Order.Preorder.Chain

namespace Cslib.Algorithms.Lean.Parallel

/-- Specification of schedules, greediness, and weighted precedence span. -/
public structure PrecedenceSchedulingData {J : Type*} [Fintype J]
    (prec : J → J → Prop) (p : J → ℕ) (m : ℕ) where
  feasible : (J → ℕ) → Prop
  greedy : (J → ℕ) → Prop
  span : ℕ
  feasible_iff : ∀ s, feasible s ↔
    (∀ i j, prec i j → s i + p i ≤ s j) ∧
    (∀ t, (Finset.univ.filter fun j => s j ≤ t ∧ t < s j + p j).card ≤ m)
  greedy_iff : ∀ s, greedy s ↔ feasible s ∧
    (∀ t j, t < s j → (∀ i, prec i j → s i + p i ≤ t) →
      (Finset.univ.filter fun i => s i ≤ t ∧ t < s i + p i).card = m)
  span_bound : ∀ c : Finset J,
    IsChain (Relation.TransGen prec) (c : Set J) → (∑ j ∈ c, p j) ≤ span
  span_attained : ∃ c : Finset J,
    IsChain (Relation.TransGen prec) (c : Set J) ∧ (∑ j ∈ c, p j) = span

/-- **Greedy schedules with precedence constraints.** Specify feasible and greedy schedules
and the weighted span for finitely many jobs with positive integer processing times, an
acyclic precedence relation, and a positive number of identical machines. Start times are
natural numbers, and each job runs non-preemptively in `[s j, s j + p j)`. Feasibility means
predecessors finish before a job starts and at most `m` jobs run in a unit slot. Greediness
means every slot with an available, unstarted job is full. Span is the maximum total
processing time of a chain in precedence reachability, including the empty chain.
Finiteness is the finite-task assumption of Graham's scheduling model; no nonempty-job
assumption is needed.

R. L. Graham, "Bounds for Certain Multiprocessing Anomalies", Bell System Technical Journal
45(9) (1966), §1.1; "Bounds on Multiprocessing Timing Anomalies", SIAM Journal on Applied
Mathematics 17(2) (1969), §§2–3. -/
public def_wanted greedyPrecedenceScheduling {J : Type*} [Fintype J]
    (prec : J → J → Prop) (hacyclic : ∀ j, ¬ Relation.TransGen prec j j)
    (p : J → ℕ) (hpos : ∀ j, 1 ≤ p j) (m : ℕ) (hm : 0 < m) :
    PrecedenceSchedulingData prec p m

end Cslib.Algorithms.Lean.Parallel
