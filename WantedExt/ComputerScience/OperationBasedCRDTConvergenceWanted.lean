/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.CausalDelivery
public import CSLibExt.Computability.Distributed.StrongEventualConsistency

namespace Cslib.Distributed.Replication

open LamportClock

/-- **Convergence of operation-based CRDTs.** An operation-based replicated object with a common
initial state, exactly-once eventual delivery to every replica, causal delivery, terminating
methods, and satisfied delivery preconditions satisfies strong eventual consistency if concurrent
updates commute on reachable states where both are enabled and preserve each other's enabledness.

Growing finite event prefixes represent the history. An issue's position identifies its update
occurrence; issuing applies it locally, and receipts naming non-issues carry no update. Replica
states are folds of their chronological update lists, whose sets are the history's delivered sets.
Effectors are total extensions of their enabled behavior. Both effectors and enabledness respect the
chosen state equivalence, so equivalent states support the same subsequent updates. Commutation is
required only after a `validUpdatePrefix` excluding the two pending occurrences, where both
preconditions hold. These prefixes range over all causally valid enabled reorderings, including
intermediate prefixes, rather than just the observed replica lists. Commutation also preserves both
preconditions. After any valid update prefix, an unapplied issued occurrence is enabled if all its
causal predecessors are present.

Strong convergence compares correct replicas at independently chosen observation ticks: equal
delivered-update sets imply equivalent states immediately. Termination concerns every started
method.

Trace formulation after Shapiro, Preguiça, Baquero and Zawirski, *Conflict-free Replicated Data
Types*, SSS 2011, §2.4, Theorem 2 (RR-7687 v2, Theorem 2.2). This formulation assumes eventual
delivery even to replicas not designated correct; the source's liveness argument requires delivery
to correct recipients. -/
public theorem_wanted strongEventualConsistency_of_concurrent_commute
    {Replica State : Type*} [DecidableEq Replica]
    (H : History Replica ℕ State) (stateEq : Setoid State)
    (tr : ℕ → List (Event Replica)) (initial : State)
    (applyUpdate : ℕ → State → State) (enabled : ℕ → State → Prop)
    (hempty : tr 0 = [])
    (hprefix : ∀ t t', t ≤ t' → (tr t).IsPrefix (tr t'))
    (hcausal : ∀ t, CausalDelivery (tr t))
    (hcommon : ∀ r, H.states 0 r = initial)
    (hdelivered : ∀ r t u,
      u ∈ H.delivered r t ↔ u ∈ replicaUpdates (tr t) r)
    (hstates : ∀ r t, H.states t r =
      (replicaUpdates (tr t) r).foldl (fun s u => applyUpdate u s) (H.states 0 r))
    (honce : ∀ r t, (replicaUpdates (tr t) r).Nodup)
    (hcomplete : ∀ t u (issue : Event Replica),
      (tr t)[u]? = some issue → issue.recvFrom = none →
      ∀ r, ∃ t' ≥ t, u ∈ H.delivered r t')
    (hterminate : Termination H)
    (hcompatible : ∀ u s s', stateEq.r s s' →
      stateEq.r (applyUpdate u s) (applyUpdate u s'))
    (henabled_compatible : ∀ u s s', stateEq.r s s' → (enabled u s ↔ enabled u s'))
    (hcommute : ∀ t a b (ea eb : Event Replica),
      (tr t)[a]? = some ea → ea.recvFrom = none →
      (tr t)[b]? = some eb → eb.recvFrom = none → a ≠ b →
      ¬Relation.TransGen (DirectlyBefore (tr t)) a b →
      ¬Relation.TransGen (DirectlyBefore (tr t)) b a →
      ∀ xs : List ℕ, validUpdatePrefix (tr t) initial applyUpdate enabled xs →
      a ∉ xs → b ∉ xs →
      let s := xs.foldl (fun s u => applyUpdate u s) initial
      enabled a s → enabled b s →
        enabled a (applyUpdate b s) ∧ enabled b (applyUpdate a s) ∧
          stateEq.r (applyUpdate b (applyUpdate a s)) (applyUpdate a (applyUpdate b s)))
    (hprecondition : ∀ t (xs : List ℕ) u (issue : Event Replica),
      validUpdatePrefix (tr t) initial applyUpdate enabled xs →
      (tr t)[u]? = some issue → issue.recvFrom = none → u ∉ xs →
      (∀ v, Relation.TransGen (DirectlyBefore (tr t)) v u → v ∈ xs) →
      enabled u (xs.foldl (fun s v => applyUpdate v s) initial)) :
    StrongEventualConsistency H stateEq

end Cslib.Distributed.Replication
