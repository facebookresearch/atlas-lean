/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.List.Forall2
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

@[expose] public section

namespace Cslib.StatefulNetworks

structure PacketSchema where
  fieldCount : ℕ
  fieldSize : Fin fieldCount → ℕ
  packets : Finset ((i : Fin fieldCount) → Fin (fieldSize i))

def Packet (S : PacketSchema) : Type :=
  {p : (i : Fin S.fieldCount) → Fin (S.fieldSize i) // p ∈ S.packets}

structure NetworkShape where
  schema : PacketSchema
  hostCount : ℕ
  middleboxCount : ℕ
  channelCount : ℕ
  portCount : Fin middleboxCount → ℕ
  stateCount : Fin middleboxCount → ℕ

inductive Endpoint (S : NetworkShape) where
  | host (h : Fin S.hostCount)
  | middlebox (m : Fin S.middleboxCount) (port : Fin (S.portCount m))

structure Transition (S : NetworkShape) (m : Fin S.middleboxCount) where
  sourceState : Fin (S.stateCount m)
  input : Packet S.schema
  inputPort : Fin (S.portCount m)
  targetState : Fin (S.stateCount m)
  output : List (Packet S.schema × Fin (S.portCount m))

structure Network where
  shape : NetworkShape
  allowedPackets : Fin shape.hostCount → Finset (Packet shape.schema)
  initialState : (m : Fin shape.middleboxCount) → Fin (shape.stateCount m)
  errorState : (m : Fin shape.middleboxCount) → Fin (shape.stateCount m)
  transitions : (m : Fin shape.middleboxCount) → List (Transition shape m)
  source : Fin shape.channelCount → Endpoint shape
  target : Fin shape.channelCount → Endpoint shape
  bidirected : ∀ e, ∃ r, source r = target e ∧ target r = source e

structure Configuration (N : Network) where
  state : (m : Fin N.shape.middleboxCount) → Fin (N.shape.stateCount m)
  queue : Fin N.shape.channelCount → List (Packet N.shape.schema)

def initialConfiguration (N : Network) : Configuration N :=
  ⟨N.initialState, fun _ => []⟩

inductive SemanticsKind where
  | ordered
  | unordered
  | orderedReverting
  | unorderedReverting
  deriving DecidableEq

def Consumes (N : Network) (kind : SemanticsKind) (p : Packet N.shape.schema)
    (before after : List (Packet N.shape.schema)) : Prop :=
  match kind with
  | .ordered | .orderedReverting => before = p :: after
  | .unordered | .unorderedReverting =>
      ∃ front back, before = front ++ p :: back ∧ after = front ++ back

def CanRevert (kind : SemanticsKind) : Prop :=
  kind = .orderedReverting ∨ kind = .unorderedReverting

def Routes (N : Network) (m : Fin N.shape.middleboxCount)
    (output : List (Packet N.shape.schema × Fin (N.shape.portCount m)))
    (routed : List (Packet N.shape.schema × Fin N.shape.channelCount)) : Prop :=
  List.Forall₂ (fun pc pe => pc.1 = pe.1 ∧ N.source pe.2 = .middlebox m pc.2)
    output routed

def appendEmissions (N : Network)
    (queues : Fin N.shape.channelCount → List (Packet N.shape.schema))
    (routed : List (Packet N.shape.schema × Fin N.shape.channelCount)) :
    Fin N.shape.channelCount → List (Packet N.shape.schema) :=
  fun e => queues e ++ routed.filterMap (fun pe => if pe.2 = e then some pe.1 else none)

def MiddleboxStep (N : Network) (kind : SemanticsKind)
    (before after : Configuration N) : Prop :=
  ∃ (m : Fin N.shape.middleboxCount) (e : Fin N.shape.channelCount)
    (t : Transition N.shape m) (remaining : List (Packet N.shape.schema))
    (routed : List (Packet N.shape.schema × Fin N.shape.channelCount)),
    t ∈ N.transitions m ∧
    N.target e = .middlebox m t.inputPort ∧
    before.state m = t.sourceState ∧
    Consumes N kind t.input (before.queue e) remaining ∧
    Routes N m t.output routed ∧
    (after.state = Function.update before.state m t.targetState ∨
      (CanRevert kind ∧ after.state = Function.update before.state m (N.initialState m))) ∧
    after.queue = appendEmissions N (Function.update before.queue e remaining) routed

def HostStep (N : Network) (before after : Configuration N) : Prop :=
  after.state = before.state ∧
    ((∃ (h : Fin N.shape.hostCount) (e : Fin N.shape.channelCount)
        (p : Packet N.shape.schema),
        N.source e = .host h ∧ p ∈ N.allowedPackets h ∧
        after.queue = Function.update before.queue e (before.queue e ++ [p])) ∨
      (∃ (h : Fin N.shape.hostCount) (e : Fin N.shape.channelCount)
        (p : Packet N.shape.schema) (remaining : List (Packet N.shape.schema)),
        N.target e = .host h ∧ before.queue e = p :: remaining ∧
        after.queue = Function.update before.queue e remaining))

structure NetworkSemantics (N : Network) where
  initial : Configuration N
  step : SemanticsKind → Configuration N → Configuration N → Prop
  error : Configuration N → Prop
  safe : SemanticsKind → Prop
  initial_eq : initial = initialConfiguration N
  step_iff : ∀ kind before after,
    step kind before after ↔ HostStep N before after ∨ MiddleboxStep N kind before after
  error_iff : ∀ c, error c ↔ ∃ m, c.state m = N.errorState m
  safety_iff : ∀ kind, safe kind ↔
    ∀ c, Relation.ReflTransGen (step kind) initial c → ¬ error c

/-- **Stateful networks of middleboxes and their safety verification problem.**
Construct the ordered, unordered, ordered reverting and unordered reverting semantics
of a finitely presented network, with exactly the steps specified by `HostStep` and
`MiddleboxStep`, initial states and empty queues, the middlebox error predicate, and
safety as absence of a reachable error configuration, including reachability in zero steps.

Finite sorts, hosts, middleboxes, ports, states and channels are numbered by `Fin`.
Packets are a finite subset of fixed-length tuples over the finite field sorts;
middlebox transition tables are finite lists and may be nondeterministic. Each emitted
packet is routed to a channel whose source is its middlebox port. No uniqueness of
channels at a port is assumed. Queues retain multiplicity and emission order and have
no length bound. Consumption precedes emission, including on a self-channel.
Unordered consumption removes one occurrence only at a middlebox; host receipt remains
FIFO. Reverting replaces the transition's target state by the initial state while
performing the same consumption and emissions. This specifies a verification problem
without asserting a decision procedure.

Source: Alpernas, Manevich, Panda, Sagiv, Shenker, Shoham and Velner,
*Abstract Interpretation of Stateful Networks*, SAS 2018, LNCS 11002, pp. 86–106,
https://doi.org/10.1007/978-3-319-99725-4_8;
https://arxiv.org/abs/1708.05904v3, Sections 2, 3 and 3.3. -/
public def_wanted statefulNetworkSemantics (N : Network) : NetworkSemantics N

end Cslib.StatefulNetworks
