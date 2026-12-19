/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Order.StrictTotalOrder
public import Mathlib.Basic.PEquiv
public import Mathlib.Data.Fintype.Defs

@[expose] public section

namespace MathlibExt.GameTheory.PriorityTopTradingCyclesWanted

open MathlibExt.Order

def AgentPointsTo {I S : Type*} (P : I → StrictTotalOrder (Option S))
    (A : Finset I) (O : Finset S) (i : I) (s : S) : Prop :=
  i ∈ A ∧ s ∈ O ∧ (P i).lt (some s) none ∧
    ∀ t ∈ O, t ≠ s → (P i).lt (some s) (some t)

def ObjectPointsTo {I S : Type*} (prio : S → StrictTotalOrder I)
    (A : Finset I) (O : Finset S) (s : S) (j : I) : Prop :=
  s ∈ O ∧ j ∈ A ∧ ∀ k ∈ A, k ≠ j → (prio s).lt j k

def IsSelfAgent {I S : Type*} (P : I → StrictTotalOrder (Option S))
    (A : Finset I) (O : Finset S) (i : I) : Prop :=
  i ∈ A ∧ ∀ s ∈ O, (P i).lt none (some s)

def IsCycleTrade {I S : Type*} (P : I → StrictTotalOrder (Option S))
    (prio : S → StrictTotalOrder I) (A : Finset I) (O : Finset S)
    (i : I) (s : S) : Prop :=
  ∃ K : ℕ, ∃ ia : Fin (K + 1) → I, ∃ os : Fin (K + 1) → S,
    (∃ k, ia k = i ∧ os k = s) ∧
    (∀ k, AgentPointsTo P A O (ia k) (os k)) ∧
    (∀ k, ObjectPointsTo prio A O (os k) (ia (k + 1)))

def IsTTCStep {I S : Type*} (P : I → StrictTotalOrder (Option S))
    (prio : S → StrictTotalOrder I) (A : Finset I) (O : Finset S)
    (assign : I → Option S) (A' : Finset I) (O' : Finset S)
    (assign' : I → Option S) : Prop :=
  (∀ i, i ∈ A' ↔ i ∈ A ∧ ¬ IsSelfAgent P A O i ∧
    ¬ ∃ s, IsCycleTrade P prio A O i s) ∧
  (∀ s, s ∈ O' ↔ s ∈ O ∧ ¬ ∃ i, IsCycleTrade P prio A O i s) ∧
  (∀ i s, IsCycleTrade P prio A O i s → assign' i = some s) ∧
  (∀ i, IsSelfAgent P A O i → assign' i = none) ∧
  (∀ i, ¬ IsSelfAgent P A O i → (¬ ∃ s, IsCycleTrade P prio A O i s) →
    assign' i = assign i)

inductive IsTTCRun {I S : Type*} [Fintype I] [Fintype S]
    (P : I → StrictTotalOrder (Option S))
    (prio : S → StrictTotalOrder I) :
    Finset I → Finset S → (I → Option S) → Prop
  | initial : IsTTCRun P prio Finset.univ Finset.univ (fun _ => none)
  | step {A : Finset I} {O : Finset S} {assign : I → Option S}
      {A' : Finset I} {O' : Finset S} {assign' : I → Option S}
      (hRun : IsTTCRun P prio A O assign)
      (hStep : IsTTCStep P prio A O assign A' O' assign') :
      IsTTCRun P prio A' O' assign'

def IsTTCOutput {I S : Type*} [Fintype I] [Fintype S]
    (P : I → StrictTotalOrder (Option S))
    (prio : S → StrictTotalOrder I) (μ : I ≃. S) : Prop :=
  ∃ O : Finset S, ∃ assign : I → Option S,
    IsTTCRun P prio ∅ O assign ∧ ∀ i, μ i = assign i

/-- **Top trading cycles for priority-based matching.** A priority-based matching problem has
finite agents `I` and finite objects `S`. Each agent `i` has a strict total preference `P i`
over `Option S`, where `none` is remaining unassigned (the agent herself), and each object `s`
has a strict total priority `prio s` over `I`, read so that `(P i).lt x y` means agent `i`
strictly prefers `x` to `y` and `(prio s).lt a b` means `a` has higher priority than `b` for
`s`; strict preferences and priorities are modeled as strict total orders. A matching is a
partial bijection `I ≃. S`, so every object goes to at most one agent.

Top trading cycles starts with every agent and object available. In each step, every available
agent with an acceptable available object points to her most preferred available object; an
available agent with none is assigned `none` and removed; every available object points to the
available agent with the highest priority for it. Each agent on a pointing cycle — an
alternating agent/object sequence in which each agent points to the next object and each
object to the next agent — receives the object she points to, and cycle agents and objects
are removed. The output is the matching of a run ending with no available agent.

Source: Atila Abdulkadiroğlu, Yeon-Koo Che, Parag A. Pathak, Alvin E. Roth and Olivier
Tercieux, "Efficiency, justified envy, and incentives in priority-based matching", American
Economic Review: Insights 2 (2020), 425–442, Section I and Section I.A.
https://doi.org/10.1257/aeri.20190307 -/
def_wanted priorityTopTradingCycles {I S : Type*} [Fintype I] [Fintype S]
    (P : I → StrictTotalOrder (Option S))
    (prio : S → StrictTotalOrder I) :
    { μ : I ≃. S // IsTTCOutput P prio μ }

end MathlibExt.GameTheory.PriorityTopTradingCyclesWanted
