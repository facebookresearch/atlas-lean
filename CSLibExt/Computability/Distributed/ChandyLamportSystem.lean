/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Foundations.Semantics.LTS.Execution
public import Mathlib.Combinatorics.Digraph.Basic

/-!
# Distributed systems with FIFO channels

The model of distributed systems of Chandy and Lamport. Processes `P`, with states in `Q`,
exchange messages in `M` along reliable FIFO channels, the edges of a directed network on the
processes.

* `Event`: an event of a process changes the state of the process and at most one channel: it
  sends a message along a channel from the process, or receives one along a channel to it
  (`Action`).
* `GlobalState`: the state of every process and the messages in transit along every channel.
* `GlobalState.CanOccur`, `GlobalState.next`: when an event can occur in a global state, and the
  global state after it.
* `System`, `System.lts`, `System.IsComputation`: a system, its labelled transition system, and
  its computations, the executions of that transition system from the initial global state.

## Implementation notes

The channels are the edges of a `Digraph` on the processes, so there is at most one channel from
one process to another, and a channel from a process to itself is allowed. A global state gives a
message sequence for every ordered pair of processes; in a computation, the pairs that are not
edges carry no message, since every message is sent along an edge.

## References

* [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of distributed
  systems* (§2)][chandy1985snapshots]
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

variable {P Q M : Type*}

/-- **Actions of events of a FIFO system.** An event of a process $p$ either changes no channel,
or sends a message $m$ along the channel from $p$ to a process $j$, or receives a message $m$
along the channel from a process $i$ to $p$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
inductive Action (P M : Type*) where
  /-- The event changes no channel. -/
  | internal : Action P M
  /-- The event sends the message `m` along the channel to `j`. -/
  | send (j : P) (m : M) : Action P M
  /-- The event receives the message `m` along the channel from `i`. -/
  | recv (i : P) (m : M) : Action P M

/-- **Events of a FIFO system.** An event is given by the process $p$ in which it occurs, the
state $s$ of $p$ immediately before it, the state $s'$ of $p$ immediately after it, and its
action: it changes no channel, or sends a message along a channel from $p$, or receives a message
along a channel to $p$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
structure Event (P Q M : Type*) where
  /-- The process in which the event occurs. -/
  proc : P
  /-- The state of the process immediately before the event. -/
  pre : Q
  /-- The state of the process immediately after the event. -/
  post : Q
  /-- What the event does to the channels. -/
  act : Action P M

/-- **Global states of a FIFO system.** A global state gives the state of every process $p$ and,
for all processes $i$ and $j$, the state of the channel from $i$ to $j$: the sequence of
messages sent along it and not yet received, oldest first.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
@[ext]
structure GlobalState (P Q M : Type*) where
  /-- The state of each process. -/
  state : P → Q
  /-- `chan i j` lists the messages in transit from `i` to `j`, oldest first. -/
  chan : P → P → List M

namespace GlobalState

/-- **Events that can occur in a global state of a FIFO system.** An event $e$ of a process $p$,
from the state $s$ of $p$, can occur in a global state $S$ if the state of $p$ in $S$ is $s$ and,
when $e$ receives a message $m$ along the channel from a process $i$ to $p$, that channel has $m$
at its head in $S$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def CanOccur (S : GlobalState P Q M) (e : Event P Q M) : Prop :=
  S.state e.proc = e.pre ∧ ∀ i m, e.act = .recv i m → (S.chan i e.proc).head? = some m

variable [DecidableEq P]

/-- **The global state after an event of a FIFO system.** The global state
$\mathrm{next}(S, e)$ after an event $e$ of a process $p$ in a global state $S$ agrees with $S$,
except that the state of $p$ is the state of $p$ after $e$; that, when $e$ sends a message $m$
along the channel from $p$ to a process $j$, the message $m$ is added at the tail of that channel;
and that, when $e$ receives a message along the channel from a process $i$ to $p$, the message at
the head of that channel is deleted.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def next (S : GlobalState P Q M) (e : Event P Q M) : GlobalState P Q M where
  state := Function.update S.state e.proc e.post
  chan i j :=
    match e.act with
    | .internal => S.chan i j
    | .send k m => if i = e.proc ∧ j = k then S.chan i j ++ [m] else S.chan i j
    | .recv k _ => if i = k ∧ j = e.proc then (S.chan i j).tail else S.chan i j

end GlobalState

/-- **FIFO systems.** A distributed system with reliable FIFO channels is given by a directed
network $G$ on its processes, whose edges $i \to j$ are the channels, an initial state for each
process, and a set of events, in which every message is sent along a channel of $G$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots], which is stated there for finitely many
processes and channels. -/
structure System (P Q M : Type*) where
  /-- The network: there is a channel from `i` to `j` when `net.Adj i j`. -/
  net : Digraph P
  /-- The initial state of each process. -/
  init : P → Q
  /-- The events of the processes. -/
  events : Set (Event P Q M)
  /-- Every message is sent along a channel of the network. -/
  adj_of_send : ∀ e ∈ events, ∀ j m, e.act = .send j m → net.Adj e.proc j

namespace System

/-- **The initial global state of a FIFO system.** Every process is in its initial state and
every channel is empty.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def initial (sys : System P Q M) : GlobalState P Q M :=
  ⟨sys.init, fun _ _ => []⟩

variable [DecidableEq P]

/-- **The transition system of a FIFO system.** An event $e$ takes a global state $S$ to a global
state $S'$ when $e$ is an event of the system that can occur in $S$ and
$S' = \mathrm{next}(S, e)$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def lts (sys : System P Q M) : LTS (GlobalState P Q M) (Event P Q M) where
  Tr S e S' := e ∈ sys.events ∧ S.CanOccur e ∧ S' = S.next e

/-- **Computations of a FIFO system.** The events $\mathit{seq} = (e_0, \dots, e_{n-1})$ form a
computation with global states $S_0, \dots, S_n$, ending in $S_n = S$, when $S_0$ is the initial
global state and each $e_k$ is an event of the system that can occur in $S_k$, with
$S_{k+1} = \mathrm{next}(S_k, e_k)$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§2)][chandy1985snapshots]. -/
def IsComputation (sys : System P Q M) (seq : List (Event P Q M)) (S : GlobalState P Q M)
    (Ss : List (GlobalState P Q M)) : Prop :=
  sys.lts.Execution sys.initial seq S Ss

end System

end Cslib.Distributed.ChandyLamport
