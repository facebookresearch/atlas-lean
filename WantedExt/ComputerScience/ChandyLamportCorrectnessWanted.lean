/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.ChandyLamport
public import CSLibExt.Computability.Distributed.ConsistentCut
public import Mathlib.Data.List.Range
public import Mathlib.Logic.Equiv.Defs

set_option autoImplicit false

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

/-- Ordinary events; messages have identities independent of their positions in an execution. -/
inductive SnapshotEvent (P M : Type*) where
  | internal (process : P)
  | send (message : M)
  | receive (message : M)

/-- An event and its process-local transition relation. -/
structure SnapshotAction (P M L : Type*) where
  event : SnapshotEvent P M
  localStep : L → L → Prop

/-- Local states and ordered queues of messages in transit. -/
structure SnapshotState (P M L : Type*) where
  processState : P → L
  channel : P → P → List M

def SnapshotAction.process {P M L : Type*} (src dst : M → P)
    (a : SnapshotAction P M L) : P :=
  match a.event with
  | .internal p => p
  | .send m => src m
  | .receive m => dst m

/-- Sends append to a queue; receipts remove its head. Only the acting process changes locally. -/
def snapshotStep {P M L : Type*} [DecidableEq P] (src dst : M → P)
    (Channel : P → P → Prop) (Allowed : SnapshotAction P M L → Prop)
    (a : SnapshotAction P M L)
    (s t : SnapshotState P M L) : Prop :=
  Allowed a ∧
    a.localStep (s.processState (a.process src dst)) (t.processState (a.process src dst)) ∧
    (∀ p, p ≠ a.process src dst → t.processState p = s.processState p) ∧
    match a.event with
    | .internal _ => t.channel = s.channel
    | .send m => Channel (src m) (dst m) ∧
        ∀ p q, t.channel p q =
          if p = src m ∧ q = dst m then s.channel p q ++ [m] else s.channel p q
    | .receive m => Channel (src m) (dst m) ∧
        s.channel (src m) (dst m) = m :: t.channel (src m) (dst m) ∧
        ∀ p q, p ≠ src m ∨ q ≠ dst m → t.channel p q = s.channel p q

/-- State transitions of the underlying distributed system. -/
def snapshotTransition {P M L : Type*} [DecidableEq P] (src dst : M → P)
    (Channel : P → P → Prop) (Allowed : SnapshotAction P M L → Prop)
    (s t : SnapshotState P M L) : Prop :=
  ∃ a : SnapshotAction P M L, snapshotStep src dst Channel Allowed a s t

/-- The ordered receipts on one channel in the half-open interval `[start, stop)`. -/
def receivedOn {P M L : Type*} [DecidableEq P] (src dst : M → P)
    (seq : ℕ → SnapshotAction P M L) (p q : P) (start stop : ℕ) : List M :=
  (List.range' start (stop - start)).filterMap fun n =>
    match (seq n).event with
    | .receive m => if src m = p ∧ dst m = q then some m else none
    | _ => none

/-- Recording and marker positions are boundaries between ordinary events. When an incoming
marker triggers recording, its receipt boundary equals the local recording boundary, so the
recorded channel is empty. -/
def recordedState {P M L : Type*} [DecidableEq P] (src dst : M → P)
    (seq : ℕ → SnapshotAction P M L) (states : ℕ → SnapshotState P M L)
    (cut : P → ℕ) (markerPos : P → P → ℕ) : SnapshotState P M L where
  processState p := (states (cut p)).processState p
  channel p q := receivedOn src dst seq p q (cut q) (markerPos p q)

/-- A completed snapshot in a reliable FIFO computation. Marker traffic is instrumentation:
`beforeMarker` and `afterMarker` express markers sent immediately after recording, before any
subsequent ordinary send, with FIFO delivery relative to ordinary messages. -/
structure SnapshotRun {P M L : Type*} [DecidableEq P] (src dst : M → P)
    (Channel : P → P → Prop) (Allowed : SnapshotAction P M L → Prop)
    (seq : ℕ → SnapshotAction P M L)
    (states : ℕ → SnapshotState P M L) (sendPos recvPos : M → ℕ)
    (cut : P → ℕ) (markerPos : P → P → ℕ) (iota phi : ℕ) (initiator : P) : Prop where
  connected : ∀ p q, Relation.ReflTransGen Channel p q
  initialEmpty : ∀ p q, (states 0).channel p q = []
  computation : ∀ n, snapshotStep src dst Channel Allowed (seq n) (states n) (states (n + 1))
  channel : ∀ m, Channel (src m) (dst m)
  reliable : ∀ n m,
    ((seq n).event = .send m ↔ n = sendPos m) ∧
    ((seq n).event = .receive m ↔ n = recvPos m)
  sendBeforeReceive : ∀ m, sendPos m < recvPos m
  interval : iota ≤ phi
  started : cut initiator = iota
  recording : ∀ p, iota ≤ cut p ∧ cut p ≤ phi
  firstMarker : ∀ p, p ≠ initiator → ∃ q, Channel q p ∧ cut p = markerPos q p
  marker : ∀ p q, Channel p q →
    cut p ≤ markerPos p q ∧ cut q ≤ markerPos p q ∧ markerPos p q ≤ phi
  termination : ∀ t, iota ≤ t →
    (∀ p q, Channel p q → markerPos p q ≤ t) → phi ≤ t
  beforeMarker : ∀ m, sendPos m < cut (src m) → recvPos m < markerPos (src m) (dst m)
  afterMarker : ∀ m, cut (src m) ≤ sendPos m → markerPos (src m) (dst m) ≤ recvPos m

/-- The existing positional snapshot-consistency theorem applies to a completed run. -/
theorem SnapshotRun.no_orphans {P M L : Type*} [DecidableEq P] (src dst : M → P)
    (Channel : P → P → Prop) (Allowed : SnapshotAction P M L → Prop)
    (seq : ℕ → SnapshotAction P M L)
    (states : ℕ → SnapshotState P M L) (sendPos recvPos : M → ℕ)
    (cut : P → ℕ) (markerPos : P → P → ℕ) (iota phi : ℕ) (initiator : P)
    (run : SnapshotRun src dst Channel Allowed seq states sendPos recvPos cut markerPos
      iota phi initiator)
    (m : M) (hrecv : recvPos m < cut (dst m)) : sendPos m < cut (src m) :=
  snapshot_consistent src dst sendPos recvPos cut markerPos
    (fun m => (run.marker (src m) (dst m) (run.channel m)).2.1) run.afterMarker m hrecv

/-- Correctness of the Chandy–Lamport snapshot algorithm: for a finite nonempty set of processes
on a strongly connected graph with reliable FIFO channels, a snapshot initiated at `S_iota`
and completed at `S_phi` is a state of another computation. The new computation agrees outside
`[iota, phi)`, permutes exactly that interval, preserves each process's event order, and moves
all prerecording events in the interval before all postrecording events. Its states agree with
the original through `S_iota` and from `S_phi` onward, and its state at a boundary `k` is the
recorded global state, including the ordered channel contents. Thus the recorded state is
reachable from `S_iota`, and `S_phi` from the recorded state. Every stable state property true
in the recorded state is true at `S_phi`; if false in the recorded state, it was false at
`S_iota`.

Messages have unique identities, and the computation starts with empty channels; messages
already in transit at initiation are represented by sends before `iota`. These are the standard
initial-computation and finite-process conventions of the sources. Recording and marker traffic
are represented by boundaries rather than ordinary state-changing events. Stability means
preservation by every transition using an action permitted by `Allowed`.

Sources: K. M. Chandy and L. Lamport, "Distributed snapshots: determining global states of
distributed systems", ACM Transactions on Computer Systems 3(1):63–75 (1985), Sections 3–4,
Theorem 1 and stable property detection, https://lamport.azurewebsites.net/pubs/chandy.pdf;
J. Aspnes, Notes on Theory of Distributed Systems, Section 6.3,
https://cs.yale.edu/homes/aspnes/classes/4650/notes.pdf. -/
public theorem_wanted snapshot_correctness {P M L : Type*} [Fintype P] [Nonempty P]
    [DecidableEq P] (src dst : M → P) (Channel : P → P → Prop)
    (Allowed : SnapshotAction P M L → Prop) (seq : ℕ → SnapshotAction P M L)
    (states : ℕ → SnapshotState P M L)
    (sendPos recvPos : M → ℕ) (cut : P → ℕ) (markerPos : P → P → ℕ)
    (iota phi : ℕ) (initiator : P)
    (run : SnapshotRun src dst Channel Allowed seq states sendPos recvPos cut markerPos
      iota phi initiator) :
    ∃ (perm : Equiv.Perm ℕ) (seq' : ℕ → SnapshotAction P M L)
      (states' : ℕ → SnapshotState P M L) (k : ℕ),
      seq' = seq ∘ perm ∧
      (∀ n, n < iota ∨ phi ≤ n → perm n = n) ∧
      (∀ n, iota ≤ n → n < phi → iota ≤ perm n ∧ perm n < phi) ∧
      (∀ n, snapshotStep src dst Channel Allowed (seq' n) (states' n) (states' (n + 1))) ∧
      (∀ n, n ≤ iota ∨ phi ≤ n → states' n = states n) ∧
      iota ≤ k ∧ k ≤ phi ∧
      (∀ n, iota ≤ n → n < phi →
        (n < k ↔ perm n < cut ((seq (perm n)).process src dst))) ∧
      (∀ a b, a < b → (seq a).process src dst = (seq b).process src dst →
        perm.symm a < perm.symm b) ∧
      states' k = recordedState src dst seq states cut markerPos ∧
      Relation.ReflTransGen (snapshotTransition src dst Channel Allowed)
        (states iota) (recordedState src dst seq states cut markerPos) ∧
      Relation.ReflTransGen (snapshotTransition src dst Channel Allowed)
        (recordedState src dst seq states cut markerPos) (states phi) ∧
      (∀ Q : SnapshotState P M L → Prop,
        (∀ s t, snapshotTransition src dst Channel Allowed s t → Q s → Q t) →
        (Q (recordedState src dst seq states cut markerPos) → Q (states phi)) ∧
        (¬ Q (recordedState src dst seq states cut markerPos) → ¬ Q (states iota)))

end Cslib.Distributed.ChandyLamport
