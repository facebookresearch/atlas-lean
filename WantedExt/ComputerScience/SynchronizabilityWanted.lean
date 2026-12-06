/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Basic

/-!
# Synchronizability of communicating machines

A system of communicating finite-state machines is synchronizable when its
observable send behavior under unbounded FIFO channels coincides with its
behavior under rendezvous communication, where each send is immediately
received; language synchronizability compares send traces only.

The definitions below are Section 2 of Alain Finkel and Etienne Lozes,
*Synchronizability of communicating finite state machines is not decidable*,
Logical Methods in Computer Science 19(4), article 33, 2023: message sets,
traces, FIFO and bounded traces, peers, systems and configurations, and
synchronizability with its sets of send traces, read in the journal version
(arXiv:1702.07213v7).
Sources: https://doi.org/10.46298/lmcs-19(4:33)2023 and
https://arxiv.org/abs/1702.07213v7.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.CommunicatingMachines

universe u

/-- **Message sets.** A message set `M = ⟨Σ_M, n, src, dst⟩` has finitely many
messages (`finite`), `n ≥ 1` peers (`npos`), and for each message `a` a sender
`src a` distinct from its receiver `dst a` (`srcNeDst`). Peers are indexed by
`Fin n`, where the source numbers them `{1, …, n}`. -/
structure MessageSet where
  Msg : Type u
  n : ℕ
  npos : 0 < n
  src : Msg → Fin n
  dst : Msg → Fin n
  srcNeDst : ∀ a, src a ≠ dst a
  finite : Fintype Msg

/-- **Actions.** Sends `!a` and receives `?a` of messages; traces are finite
sequences (`List`) of actions. -/
inductive Action (M : MessageSet.{u}) where
  | send : M.Msg → Action M
  | recv : M.Msg → Action M

/-- **Acting peer.** A send `!a` is performed by `src a`, a receive `?a` by
`dst a`. -/
def peerOf (M : MessageSet.{u}) : Action M → Fin M.n
  | .send a => M.src a
  | .recv a => M.dst a

/-- **Actions of one peer.** The sends and receives performed by peer `i`. -/
def PeerAction (M : MessageSet.{u}) (i : Fin M.n) :=
  { a : Action M // peerOf M a = i }

/-- **Peers.** Each peer `ℳ_i` is a finite automaton over the actions of peer
`i`: finitely many states (`finite`), an initial state (`init`), and a
transition relation (`step`). All states are accepting, so a word is accepted
exactly when a run over it exists (`PeerAccepts`). -/
structure Peer (M : MessageSet.{u}) (i : Fin M.n) where
  State : Type u
  finite : Fintype State
  init : State
  step : State → PeerAction M i → State → Prop

/-- **Runs.** `PeerRun M i P w s` holds when peer `P` can move from its initial
state to `s` along the word `w`. -/
inductive PeerRun (M : MessageSet.{u}) (i : Fin M.n) (P : Peer M i) :
    List (PeerAction M i) → P.State → Prop where
  | nil : PeerRun M i P [] P.init
  | snoc {w : List (PeerAction M i)} {a : PeerAction M i} {s s' : P.State} :
      PeerRun M i P w s → P.step s a s' → PeerRun M i P (w ++ [a]) s'

/-- **Acceptance.** All states accept: `P` accepts `w` when some run over `w`
exists. -/
def PeerAccepts (M : MessageSet.{u}) (i : Fin M.n) (P : Peer M i)
    (w : List (PeerAction M i)) : Prop :=
  ∃ s, PeerRun M i P w s

/-- **Projection.** The subsequence of `τ` performed by peer `i`. -/
def project (M : MessageSet.{u}) (i : Fin M.n) (τ : List (Action M)) :
    List (PeerAction M i) :=
  τ.filterMap fun a => if h : peerOf M a = i then some ⟨a, h⟩ else none

/-- **Sent messages.** Messages sent from `i` to `j` along `τ`, in order. -/
def sentMsgs (M : MessageSet.{u}) (i j : Fin M.n) (τ : List (Action M)) :
    List M.Msg :=
  τ.filterMap fun
    | .send m => if M.src m = i ∧ M.dst m = j then some m else none
    | .recv _ => none

/-- **Received messages.** Messages received by `j` from `i` along `τ`, in
order. -/
def receivedMsgs (M : MessageSet.{u}) (i j : Fin M.n) (τ : List (Action M)) :
    List M.Msg :=
  τ.filterMap fun
    | .send _ => none
    | .recv m => if M.src m = i ∧ M.dst m = j then some m else none

/-- **FIFO traces.** In every prefix, on every channel `i → j`, the received
messages form a prefix of the sent messages. -/
def IsFIFO (M : MessageSet.{u}) (τ : List (Action M)) : Prop :=
  ∀ (π suffix : List (Action M)), τ = π ++ suffix → ∀ i j : Fin M.n, i ≠ j →
    ∃ rest, sentMsgs M i j π = receivedMsgs M i j π ++ rest

/-- **Pending messages.** Messages sent but not yet received on `i → j`. -/
def pending (M : MessageSet.{u}) (i j : Fin M.n) (π : List (Action M)) : ℕ :=
  (sentMsgs M i j π).length - (receivedMsgs M i j π).length

/-- **Bounded FIFO traces.** FIFO, with moreover at most `k` messages pending
in each channel at every prefix. -/
def IsBoundedFIFO (M : MessageSet.{u}) (k : ℕ) (τ : List (Action M)) : Prop :=
  IsFIFO M τ ∧
    ∀ (π suffix : List (Action M)), τ = π ++ suffix → ∀ i j : Fin M.n, i ≠ j →
      pending M i j π ≤ k

/-- **Synchronous traces.** Traces of the form `!a₁ ?a₁ ⋯ !a_ℓ ?a_ℓ`: every
send is immediately received. -/
inductive IsSynchronous (M : MessageSet.{u}) : List (Action M) → Prop where
  | nil : IsSynchronous M []
  | cons {τ : List (Action M)} {m : M.Msg} :
      IsSynchronous M τ →
        IsSynchronous M (Action.send m :: Action.recv m :: τ)

/-- **Stable traces.** Every channel is empty at the end: per channel, what was
sent is exactly what was received. -/
def IsStableTrace (M : MessageSet.{u}) (τ : List (Action M)) : Prop :=
  ∀ i j : Fin M.n, i ≠ j → sentMsgs M i j τ = receivedMsgs M i j τ

/-- **Systems.** A system `𝒮 = (ℳ₁, …, ℳₙ)` is one peer per index. -/
def System (M : MessageSet.{u}) := (i : Fin M.n) → Peer M i

/-- **Channel indices.** Ordered pairs of distinct peers: peer-to-peer
semantics has one FIFO channel per such pair. -/
def ChannelIdx (M : MessageSet.{u}) := { p : Fin M.n × Fin M.n // p.1 ≠ p.2 }

/-- **Configurations.** A state of each peer plus the content of each channel. -/
structure Config (M : MessageSet.{u}) (S : System M) where
  peer : (i : Fin M.n) → (S i).State
  channel : ChannelIdx M → List M.Msg

/-- **Initial configuration.** Initial peer states and empty channels. -/
def initConfig (M : MessageSet.{u}) (S : System M) : Config M S :=
  { peer := fun i => (S i).init, channel := fun _ => [] }

/-- **Channel steps.** A send by `i` to `j` appends to `w_{i,j}`; a receive by
`j` from `i` removes the head of `w_{i,j}`. All other channels are unchanged. -/
def ChannelStep (M : MessageSet.{u}) (ch ch' : ChannelIdx M → List M.Msg)
    (a : Action M) : Prop :=
  match a with
  | .send m =>
      let p : ChannelIdx M := ⟨(M.src m, M.dst m), M.srcNeDst m⟩
      ch' p = ch p ++ [m] ∧ ∀ q : ChannelIdx M, q ≠ p → ch' q = ch q
  | .recv m =>
      let p : ChannelIdx M := ⟨(M.src m, M.dst m), M.srcNeDst m⟩
      (∃ rest : List M.Msg, ch p = m :: rest ∧ ch' p = rest) ∧
        ∀ q : ChannelIdx M, q ≠ p → ch' q = ch q

/-- **Execution steps.** The peer performing `a` takes a transition on `a`,
the channels evolve by `a`, and every other peer keeps its state. -/
inductive SysStep (M : MessageSet.{u}) (S : System M) :
    Config M S → Action M → Config M S → Prop where
  | mk {γ γ' : Config M S} {a : Action M} {i : Fin M.n} (hi : peerOf M a = i) :
      (S i).step (γ.peer i) ⟨a, hi⟩ (γ'.peer i) →
      ChannelStep M γ.channel γ'.channel a →
      (∀ j : Fin M.n, j ≠ i → γ'.peer j = γ.peer j) →
      SysStep M S γ a γ'

/-- **Executions.** `LeadsTo M S γ τ γ'` holds when `τ` drives `γ` to `γ'`. -/
inductive LeadsTo (M : MessageSet.{u}) (S : System M) :
    Config M S → List (Action M) → Config M S → Prop where
  | nil {γ : Config M S} : LeadsTo M S γ [] γ
  | cons {γ γ' γ'' : Config M S} {a : Action M} {τ : List (Action M)} :
      SysStep M S γ a γ' → LeadsTo M S γ' τ γ'' →
        LeadsTo M S γ (a :: τ) γ''

/-- **Traces of a system.** Traces executable from the initial configuration;
equivalently (Finkel and Lozes, Section 2), the FIFO traces whose projection
on each peer is accepted (`IsAcceptedTrace`). -/
def IsTraceOf (M : MessageSet.{u}) (S : System M) (τ : List (Action M)) : Prop :=
  ∃ γ : Config M S, LeadsTo M S (initConfig M S) τ γ

/-- **Accepted-trace characterization.** FIFO traces whose projection on each
peer `i` is accepted by `ℳ_i`: the equivalent form of `IsTraceOf`. -/
def IsAcceptedTrace (M : MessageSet.{u}) (S : System M)
    (τ : List (Action M)) : Prop :=
  IsFIFO M τ ∧ ∀ i : Fin M.n, PeerAccepts M i (S i) (project M i τ)

/-- **Stable configurations.** All channels are empty. -/
def IsStableConfig (M : MessageSet.{u}) (S : System M) (γ : Config M S) : Prop :=
  ∀ p : ChannelIdx M, γ.channel p = []

/-- **Send projection.** `τ↾! `: the sequence of messages sent along `τ`. -/
def sendProj (M : MessageSet.{u}) (τ : List (Action M)) : List M.Msg :=
  τ.filterMap fun
    | .send m => some m
    | .recv _ => none

/-- **`Tr_k(𝒮)` for `k ≥ 1`.** The `k`-bounded traces of `𝒮`. -/
def tracesBounded (M : MessageSet.{u}) (S : System M) (k : ℕ) :
    Set (List (Action M)) :=
  { τ | IsTraceOf M S τ ∧ IsBoundedFIFO M k τ }

/-- **`Tr₀(𝒮)`.** The synchronous traces of `𝒮` (rendezvous communication). -/
def tracesSync (M : MessageSet.{u}) (S : System M) : Set (List (Action M)) :=
  { τ | IsTraceOf M S τ ∧ IsSynchronous M τ }

/-- **`Tr_k(𝒮)` for all `k`.** Synchronous traces at `k = 0`, `k`-bounded
traces above. -/
def tracesAt (M : MessageSet.{u}) (S : System M) : ℕ → Set (List (Action M))
  | 0 => tracesSync M S
  | k + 1 => tracesBounded M S (k + 1)

/-- **`Tr(𝒮)`.** All traces: the union over `k ≥ 0` of `Tr_k(𝒮)`. -/
def tracesUnbounded (M : MessageSet.{u}) (S : System M) :
    Set (List (Action M)) :=
  { τ | ∃ k : ℕ, τ ∈ tracesAt M S k }

/-- **`sTrᵂ` over a trace set.** Send projections of the traces in `T`. -/
def sendTracesWeakOf (M : MessageSet.{u}) (T : Set (List (Action M))) :
    Set (List M.Msg) :=
  { w | ∃ τ : List (Action M), τ ∈ T ∧ sendProj M τ = w }

/-- **Send observations.** Either a bare send trace or a send trace together
with the stable configuration reached. -/
def SendObs (M : MessageSet.{u}) (S : System M) :=
  List M.Msg ⊕ (List M.Msg × Config M S)

/-- **`sTr` over a trace set.** The send projections together with the pairs
`(τ↾!, γ)` for traces `τ` in `T` leading to a stable configuration `γ`. -/
def sendTracesOf (M : MessageSet.{u}) (S : System M)
    (T : Set (List (Action M))) : Set (SendObs M S) :=
  { o |
    (∃ w : List M.Msg, o = .inl w ∧ w ∈ sendTracesWeakOf M T) ∨
      ∃ τ : List (Action M), ∃ γ : Config M S,
        τ ∈ T ∧ LeadsTo M S (initConfig M S) τ γ ∧ IsStableConfig M S γ ∧
          o = .inr (sendProj M τ, γ) }

/-- **`sTrᵂ_k(𝒮)`.** Send traces over `Tr_k(𝒮)`. -/
def sendTracesWeak (M : MessageSet.{u}) (S : System M) (k : ℕ) :
    Set (List M.Msg) :=
  sendTracesWeakOf M (tracesAt M S k)

/-- **`sTr_k(𝒮)`.** Send observations over `Tr_k(𝒮)`. -/
def sendTraces (M : MessageSet.{u}) (S : System M) (k : ℕ) :
    Set (SendObs M S) :=
  sendTracesOf M S (tracesAt M S k)

/-- **`sTrᵂ(𝒮)`.** Send traces over all traces. -/
def sendTracesWeakU (M : MessageSet.{u}) (S : System M) : Set (List M.Msg) :=
  sendTracesWeakOf M (tracesUnbounded M S)

/-- **`sTr(𝒮)`.** Send observations over all traces. -/
def sendTracesU (M : MessageSet.{u}) (S : System M) : Set (SendObs M S) :=
  sendTracesOf M S (tracesUnbounded M S)

/-- **Observation mode.** `strong` observes send traces together with the
stable configurations reached (`sTr`); `weak` observes send traces only
(`sTrᵂ`), the language-synchronizability convention. -/
inductive SyncMode where
  | strong : SyncMode
  | weak : SyncMode

/-- **Observations under a mode.** Strong observations are `SendObs`
(send traces plus stable-configuration pairs); weak observations are bare
send traces. -/
def SyncObs (mode : SyncMode) (M : MessageSet.{u}) (S : System M) : Type u :=
  match mode with
  | .strong => SendObs M S
  | .weak => List M.Msg

/-- **Send observations over a trace set, by mode.** `sendTracesOf` under
`strong`, `sendTracesWeakOf` under `weak`. -/
def sendObs (mode : SyncMode) (M : MessageSet.{u}) (S : System M)
    (T : Set (List (Action M))) : Set (SyncObs mode M S) :=
  match mode with
  | .strong => sendTracesOf M S T
  | .weak => sendTracesWeakOf M T

/-- **Send observations over `Tr_k(𝒮)`, by mode.** -/
def sendObsAt (mode : SyncMode) (M : MessageSet.{u}) (S : System M) (k : ℕ) :
    Set (SyncObs mode M S) :=
  sendObs mode M S (tracesAt M S k)

/-- **Send observations over all traces, by mode.** -/
def sendObsU (mode : SyncMode) (M : MessageSet.{u}) (S : System M) :
    Set (SyncObs mode M S) :=
  sendObs mode M S (tracesUnbounded M S)

/-- **Synchronizability, both observation modes.** `𝒮` is synchronizable
under `mode` when its observable send behavior under unbounded FIFO channels
coincides with its behavior under rendezvous communication, where each send
is immediately received: the send observations over `Tr₀(𝒮)` equal those
over `Tr(𝒮)`. The pinned equation is that equality. The `strong` instance
compares `sTr` (send traces together with the stable configurations
reached), the `weak` instance compares `sTrᵂ` (send traces only), i.e.
language synchronizability.

Source: Alain Finkel and Etienne Lozes, *Synchronizability of communicating
finite state machines is not decidable*, Logical Methods in Computer Science
19(4), article 33, 2023, Section 2, read in the journal version
(arXiv:1702.07213v7). -/
public def_wanted IsSynchronizable (mode : SyncMode) (M : MessageSet.{u})
    (S : System M) :
    { P : Prop // P = (sendObsAt mode M S 0 = sendObsU mode M S) }

end Cslib.CommunicatingMachines
