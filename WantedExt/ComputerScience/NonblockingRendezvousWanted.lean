/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Multiset.Count
public import Mathlib.Logic.Relation
public import Mathlib.Order.Disjoint

/-!
# Rendez-vous protocols with non-blocking semantics

A rendez-vous protocol is a finite-state process run by any number of identical
copies that synchronize in pairs on messages. Under the non-blocking semantics
a process may also send a message that no other process can receive, and then
moves on alone. This module states the framework: protocols, configurations,
the three-rule step relation and its reflexive-transitive closure, wait-only
protocols, and the state coverability and synchronization problems.

Reference: Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Safety
Analysis of Parameterised Networks with Non-Blocking Rendez-Vous", in 34th
International Conference on Concurrency Theory (CONCUR 2023), Leibniz
International Proceedings in Informatics 279, article 7, pp. 7:1-7:17, 2023,
doi:10.4230/LIPIcs.CONCUR.2023.7; read in arXiv:2307.04546v1,
https://arxiv.org/abs/2307.04546v1 (Definition 2.1 with the non-blocking
semantics and Remark 2.3 in Section 2.1, the verification problems of
Section 2.2, and the definition of wait-only protocols in Section 5, in the
numbering of that version).
-/

@[expose] public section

namespace WantedExt.ComputerScience.NonblockingRendezvousWanted

/-- **Actions.** The actions of a rendez-vous protocol over the alphabet $Σ$:
the internal action $τ$ (`internal`), requests $!m$ sending $m$ (`req m`) and
answers $?m$ receiving $m$ (`ans m`). -/
inductive RVAction (A : Type*) where
  | internal : RVAction A
  | req : A → RVAction A
  | ans : A → RVAction A
deriving DecidableEq

/-- **Rendez-vous protocol.** A rendez-vous protocol
$𝒫 = (Q, Σ, q_{in}, q_f, T)$ with a finite set $Q$ of states, a finite
alphabet $Σ$ (`Fintype`), an initial state $q_{in}$ (`q_in`), a final state
$q_f$ and a finite set $T$ of transitions (`Finset`). -/
structure RVProtocol (Q : Type*) (A : Type*) [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] where
  q_in : Q
  q_f : Q
  T : Finset (Q × RVAction A × Q)

/-- **Configuration.** A configuration is a nonempty multiset $C$ over $Q$
(`multi`), where $C(q)$ (`Multiset.count`) is the number of processes in
state $q$. -/
structure Config {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) where
  multi : Multiset Q
  nonempty : 0 < multi.card

/-- **Initial configuration.** A configuration is initial when all its
processes are in $q_{in}$. -/
def IsInitial {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) (C : Config P) : Prop :=
  ∀ q ∈ C.multi, q = P.q_in

/-- **Non-blocking step relation.** For configurations $C, C'$ of the same
size and $m ∈ Σ$, $C → C'$ holds by one of the three rules below, where
$\{q\}$ is the one-element multiset and $+$, $-$ are multiset sum and
difference. The multiset equations force $C$ and $C'$ to have the same
size. -/
inductive Step {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) :
    Config P → Config P → Prop where
  /-- Internal step: $(q, τ, q') ∈ T$, $C(q) > 0$ and
  $C' = C - \{q\} + \{q'\}$. -/
  | internal {C C' : Config P} {q q' : Q} (hT : (q, RVAction.internal, q') ∈ P.T)
      (hpos : 0 < C.multi.count q) (heq : C'.multi = C.multi - {q} + {q'}) :
      Step P C C'
  /-- Rendez-vous step: $(q_1, !m, q_1') ∈ T$ and $(q_2, ?m, q_2') ∈ T$,
  $\{q_1, q_2\} ≤ C$ as multisets (so $C(q_1) ≥ 2$ when $q_1 = q_2$) and
  $C' = C - \{q_1, q_2\} + \{q_1', q_2'\}$. -/
  | rendezvous {C C' : Config P} {m : A} {q1 q1' q2 q2' : Q}
      (hT1 : (q1, RVAction.req m, q1') ∈ P.T)
      (hT2 : (q2, RVAction.ans m, q2') ∈ P.T)
      (hle : ({q1, q2} : Multiset Q) ≤ C.multi)
      (heq : C'.multi = C.multi - {q1, q2} + {q1', q2'}) : Step P C C'
  /-- Non-blocking request step: $(q_1, !m, q_1') ∈ T$, $C(q_1) > 0$, no
  process of $C - \{q_1\}$ is in a state with an outgoing $?m$ transition,
  and $C' = C - \{q_1\} + \{q_1'\}$. -/
  | nonblocking {C C' : Config P} {m : A} {q1 q1' : Q}
      (hT : (q1, RVAction.req m, q1') ∈ P.T) (hpos : 0 < C.multi.count q1)
      (hnb : ∀ q2 ∈ C.multi - {q1}, ∀ q2', (q2, RVAction.ans m, q2') ∉ P.T)
      (heq : C'.multi = C.multi - {q1} + {q1'}) : Step P C C'

/-- **Reachability.** $→^*$ is the reflexive-transitive closure of $→$. -/
def Reachable {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) (C C' : Config P) :
    Prop :=
  Relation.ReflTransGen (Step P) C C'

/-- **Existential final configurations.** A configuration with $C(q_f) > 0$,
so one of its processes is in the final state. -/
def FinalE {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) (C : Config P) : Prop :=
  0 < C.multi.count P.q_f

/-- **Universal final configurations.** A configuration all of whose
processes are in the final state. -/
def FinalA {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) (C : Config P) : Prop :=
  ∀ q ∈ C.multi, q = P.q_f

/-- **Wait-only protocol.** $𝒫$ is wait-only when $Q$ splits into active
states $Q_A ∋ q_{in}$ and waiting states $Q_W$ (a partition: disjoint with
every state on one side) such that no answer $?m$ leaves an active state
and no request $!m$ and no internal action leaves a waiting state. -/
def IsWaitOnly {Q : Type*} {A : Type*} [Fintype Q] [DecidableEq Q]
    [Fintype A] [DecidableEq A] (P : RVProtocol Q A) : Prop :=
  ∃ QA QW : Finset Q, P.q_in ∈ QA ∧ Disjoint QA QW ∧ (∀ q, q ∈ QA ∨ q ∈ QW) ∧
    (∀ q ∈ QA, ∀ m q', (q, RVAction.ans m, q') ∉ P.T) ∧
    (∀ q ∈ QW, ∀ m q', (q, RVAction.req m, q') ∉ P.T) ∧
    (∀ q ∈ QW, ∀ q', (q, RVAction.internal, q') ∉ P.T)

/-- **The verification problems (specification).** The state coverability
question `cover` and the synchronization question `synch` for a protocol,
each characterized by the reachability question it asks: the number of
processes is not fixed, it is chosen by the initial configuration. The
`waitOnly` question records whether the protocol is wait-only
(`IsWaitOnly`). -/
structure VerificationProblems {Q : Type*} {A : Type*} [Fintype Q]
    [DecidableEq Q] [Fintype A] [DecidableEq A] (P : RVProtocol Q A) where
  cover : Prop
  synch : Prop
  waitOnly : Prop
  cover_iff : cover ↔
    ∃ C0 : Config P, IsInitial P C0 ∧
      ∃ Cf : Config P, FinalE P Cf ∧ Reachable P C0 Cf
  synch_iff : synch ↔
    ∃ C0 : Config P, IsInitial P C0 ∧
      ∃ Cf : Config P, FinalA P Cf ∧ Reachable P C0 Cf
  waitOnly_iff : waitOnly ↔ IsWaitOnly P

/-- **State coverability, synchronization, and the wait-only class for
non-blocking rendez-vous protocols.** Given $𝒫$, the state coverability
problem asks whether $C_0 →^* C_f$ for some initial $C_0$ and some $C_f$
with $C_f(q_f) > 0$, and the synchronization problem asks whether
$C_0 →^* C_f$ for some initial $C_0$ and some $C_f$ all of whose processes
are in $q_f$. The `waitOnly` component records whether $𝒫$ is wait-only:
$Q$ splits into active states $Q_A ∋ q_{in}$ and waiting states $Q_W$ with
no answer leaving an active state and no request or internal action
leaving a waiting state.

Source: Lucie Guillou, Arnaud Sangnier and Nathalie Sznajder, "Safety
Analysis of Parameterised Networks with Non-Blocking Rendez-Vous", CONCUR
2023, LIPIcs 279, article 7; arXiv:2307.04546v1,
https://arxiv.org/abs/2307.04546v1, Definition 2.1 with the non-blocking
semantics and Remark 2.3 in Section 2.1, the verification problems of
Section 2.2, and the definition of wait-only protocols in Section 5. -/
public def_wanted verificationProblems {Q : Type*} {A : Type*}
    [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A]
    (P : RVProtocol Q A) : VerificationProblems P

end WantedExt.ComputerScience.NonblockingRendezvousWanted
