/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.Basic

/-!
# Generalized synchronizability of mailbox systems is undecidable

Di Giusto, Laversa and Peters, *Synchronisability in Mailbox Communication*, EXPRESS/SOS 2024,
EPTCS 412 (2024), 19–34, Theorem 3.5: whether a network of communicating automata with arbitrary
accepting states has, under mailbox communication, the same traces as under synchronous
communication is undecidable.

A network is given as concrete data so that it can be the input of a multi-stack machine.
Participants are the indices `0, …, n - 1` of a list of automata. A message is a triple
`(p, q, a)` of naturals: sender `p`, receiver `q` and content `a` (Section 2: each message
consists of a sender, a receiver and some finite information). An action is a pair `(b, m)`:
the send of `m` by its sender if `b = true`, its receive by its receiver if `b = false`. An
automaton is a triple `(s₀, δ, F)`: initial state, list of transitions `(s, act, s')` and list of
final states, states being naturals. All these sets are finite, and the message set of the
network is the set of messages occurring in its transitions, as Definition 2.1 requires.
Well-formedness asks every transition of participant `p` to be an action of `p` on a message
between two distinct participants of the network.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Decidability.MailboxSynchronizability

/-- A message `(p, q, a)`: sender `p`, receiver `q` and content `a`, all natural numbers. -/
abbrev Message := ℕ × ℕ × ℕ

/-- An action `(b, m)`: the send `p!q a` of `m = (p, q, a)` if `b = true`, the receive
`q?p a` of `m` if `b = false`. -/
abbrev Action := Bool × Message

/-- A transition `(s, act, s')` from state `s` to state `s'` labeled by `act`; states are
natural numbers. -/
abbrev Transition := ℕ × Action × ℕ

/-- A finite automaton `(s₀, δ, F)`: initial state, transitions and final states. -/
abbrev Automaton := ℕ × List Transition × List ℕ

/-- A network of communicating automata: the participants of a network of `n` automata are
`0, …, n - 1`, and participant `p` runs the automaton at index `p`. -/
abbrev Network := List Automaton

/-- **Automaton of a participant.** The automaton of participant `p` (the empty automaton for
`p` outside the network). -/
def automaton (N : Network) (p : ℕ) : Automaton := N.getD p (0, [], [])

/-- Well-formed networks (Section 2 and Definition 2.1): every transition of participant `p` is a
send by `p` or a receive by `p` of a message whose sender and receiver are distinct
participants. -/
def WellFormed (N : Network) : Prop :=
  ∀ p < N.length, ∀ (s : ℕ) (b : Bool) (m : Message) (s' : ℕ),
    (s, (b, m), s') ∈ (automaton N p).2.1 →
      m.1 ≠ m.2.1 ∧ m.1 < N.length ∧ m.2.1 < N.length ∧
        (b = true → m.1 = p) ∧ (b = false → m.2.1 = p)

/-- A configuration of the mailbox system: the state of each participant and the content of
its FIFO mailbox. -/
structure MailboxConfig where
  /-- The current state of each participant. -/
  state : ℕ → ℕ
  /-- The mailbox of each participant, head first. -/
  buffer : ℕ → List Message

/-- One step of the mailbox system. A send of `m = (p, q, a)` moves `p` along a matching
transition and appends `m` to the mailbox of `q`, whoever the sender; a receive of `m` moves `q`
along a matching transition and needs `m` at the head of the mailbox of `q`, which it removes. -/
inductive MailboxStep (N : Network) : MailboxConfig → Action → MailboxConfig → Prop
  | send (c : MailboxConfig) (m : Message) (s' : ℕ)
      (h : (c.state m.1, (true, m), s') ∈ (automaton N m.1).2.1) :
      MailboxStep N c (true, m)
        ⟨Function.update c.state m.1 s',
          Function.update c.buffer m.2.1 (c.buffer m.2.1 ++ [m])⟩
  | receive (c : MailboxConfig) (m : Message) (s' : ℕ) (rest : List Message)
      (h : (c.state m.2.1, (false, m), s') ∈ (automaton N m.2.1).2.1)
      (hb : c.buffer m.2.1 = m :: rest) :
      MailboxStep N c (false, m)
        ⟨Function.update c.state m.2.1 s', Function.update c.buffer m.2.1 rest⟩

/-- A run of the mailbox system from `c` to `c'` performing the actions `e`. -/
inductive MailboxRun (N : Network) : MailboxConfig → List Action → MailboxConfig → Prop
  | nil (c : MailboxConfig) : MailboxRun N c [] c
  | cons {c c' c'' : MailboxConfig} {act : Action} {e : List Action} :
      MailboxStep N c act c' → MailboxRun N c' e c'' → MailboxRun N c (act :: e) c''

/-- The initial configuration: every participant in its initial state, every mailbox empty. -/
def mailboxInit (N : Network) : MailboxConfig := ⟨fun p ↦ (automaton N p).1, fun _ ↦ []⟩

/-- The states `st` are final when every participant is in one of its final states. -/
def IsFinal (N : Network) (st : ℕ → ℕ) : Prop := ∀ p < N.length, st p ∈ (automaton N p).2.2

/-- The send actions of a sequence of actions, as the list of messages sent. -/
def sends (e : List Action) : List Message :=
  e.filterMap fun act ↦ if act.1 then some act.2 else none

/-- The traces of the mailbox system: the projections on send actions of its executions, the
action sequences from the initial configuration to a final one (mailbox contents arbitrary). -/
def mailboxTraces (N : Network) : Set (List Message) :=
  {w | ∃ (e : List Action) (c : MailboxConfig),
    MailboxRun N (mailboxInit N) e c ∧ IsFinal N c.state ∧ sends e = w}

/-- One step of the synchronous system: the send of `m = (p, q, a)` by `p` and its receive by
`q` happen together, both participants moving along matching transitions. -/
inductive SyncStep (N : Network) : (ℕ → ℕ) → Message → (ℕ → ℕ) → Prop
  | mk (st : ℕ → ℕ) (m : Message) (s₁ s₂ : ℕ)
      (h₁ : (st m.1, (true, m), s₁) ∈ (automaton N m.1).2.1)
      (h₂ : (st m.2.1, (false, m), s₂) ∈ (automaton N m.2.1).2.1) :
      SyncStep N st m (Function.update (Function.update st m.1 s₁) m.2.1 s₂)

/-- A run of the synchronous system from the states `st` to `st'` exchanging the messages `w`,
one synchronous send-receive step per message. -/
inductive SyncRun (N : Network) : (ℕ → ℕ) → List Message → (ℕ → ℕ) → Prop
  | nil (st : ℕ → ℕ) : SyncRun N st [] st
  | cons {st st' st'' : ℕ → ℕ} {m : Message} {w : List Message} :
      SyncStep N st m st' → SyncRun N st' w st'' → SyncRun N st (m :: w) st''

/-- The traces of the synchronous system: the sequences of messages sent along its executions
from the initial states to final states. -/
def syncTraces (N : Network) : Set (List Message) :=
  {w | ∃ st : ℕ → ℕ, SyncRun N (fun p ↦ (automaton N p).1) w st ∧ IsFinal N st}

/-- Synchronizability (Definition 2.9): the mailbox system and the synchronous system have the
same traces. -/
def Synchronizable (N : Network) : Prop := mailboxTraces N = syncTraces N

/-- **Generalized synchronizability of mailbox systems is undecidable.** No multi-stack Turing
machine decides, for a network of communicating finite automata with arbitrary final states
(given as concrete data: finitely many participants, finite automata whose transitions are
sends and receives of the participant on messages between distinct participants), whether the
network is well formed and its mailbox system is synchronizable, that is, the send projections
of the executions reaching a configuration where every participant is in a final state are the
same under mailbox (one FIFO buffer per receiver) and under synchronous communication.
This is Theorem 3.5 of C. Di Giusto, L. Laversa and K. Peters, *Synchronisability in Mailbox
Communication*, EXPRESS/SOS 2024, EPTCS 412 (2024), 19–34, doi:10.4204/EPTCS.412.3. -/
theorem_wanted not_tm2Decidable_synchronizable :
    ¬TM2Decidable fun N : Network ↦ WellFormed N ∧ Synchronizable N

end Cslib.Decidability.MailboxSynchronizability
