/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.ChandyLamportReordering

/-!
# Correctness of the Chandy–Lamport snapshot algorithm

The Chandy–Lamport algorithm, superimposed on a FIFO system of `ChandyLamportSystem.lean`, and
its correctness. A process records its state spontaneously or when it receives its first marker,
and then sends a marker along each of its outgoing channels; the state it records for an incoming
channel is the sequence of messages it receives along that channel after recording its state and
before receiving the marker along it.

* `SnapshotState`, `SnapshotStep`, `System.snapshotLTS`: the states and steps of a FIFO system
  running the algorithm, with markers in transit along the channels, and its transition system.
* `SnapshotState.Terminated`, `SnapshotState.recordedState`: termination, and the recorded
  global state.
* `snapshot_correct`: Theorem 1 of Chandy and Lamport. In a run that ends with the algorithm
  terminated, the events of the system form a computation, and a computation that permutes the
  events between the initiation and the termination of the algorithm passes through the recorded
  global state; so the recorded state is reachable from the global state at initiation, the
  global state at termination is reachable from it, and stable properties transfer accordingly.

## Implementation notes

A process sends its markers in the step in which it records its state, which the marker-sending
rule allows. The algorithm is initiated by one or more processes that record their states
spontaneously. Termination is assumed rather than derived: the source assumes a strongly
connected network, under which every process records its state, and receives a marker along every
incoming channel, once some process has recorded its state.

## References

* [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of distributed
  systems* (§3, §4, §5)][chandy1985snapshots]
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

variable {P Q M : Type*}

/-! ### The Chandy–Lamport snapshot algorithm -/

/-- **States of a FIFO system running the Chandy–Lamport algorithm.** Such a state gives the
state of every process; for every ordered pair of processes $i, j$, the items in transit along the
channel from $i$ to $j$, oldest first, each a message or a marker; the state that each process has
recorded, if it has recorded one; for every ordered pair of processes $i, j$, the messages that
$j$ has recorded for the channel from $i$ to $j$; and whether $j$ has received the marker sent
along that channel.

Source: introduced here, for the marker algorithm of [K. M. Chandy and L. Lamport, *Distributed
snapshots: determining global states of distributed systems* (§3.2)][chandy1985snapshots]. -/
@[ext]
structure SnapshotState (P Q M : Type*) where
  /-- The state of each process. -/
  state : P → Q
  /-- `chan i j` lists the items in transit from `i` to `j`, oldest first: `some m` is the
  message `m` and `none` is a marker. -/
  chan : P → P → List (Option M)
  /-- The state recorded by each process, if it has recorded one. -/
  recorded : P → Option Q
  /-- `chanRecord i j` lists the messages that `j` has recorded for the channel from `i`. -/
  chanRecord : P → P → List M
  /-- `markerReceived i j` says whether `j` has received the marker from `i`. -/
  markerReceived : P → P → Bool

/-- **Steps of the Chandy–Lamport algorithm.** A step of a FIFO system running the
Chandy–Lamport algorithm is an event of the system, the spontaneous recording of its state by a
process, or the receipt by a process $j$ of the marker at the head of the channel from a process
$i$.

Source: introduced here, for the marker algorithm of [K. M. Chandy and L. Lamport, *Distributed
snapshots: determining global states of distributed systems* (§3.2)][chandy1985snapshots]. -/
inductive SnapshotStep (P Q M : Type*) where
  /-- An event of the system. -/
  | event (e : Event P Q M) : SnapshotStep P Q M
  /-- Process `p` records its state spontaneously. -/
  | record (p : P) : SnapshotStep P Q M
  /-- Process `j` receives the marker at the head of the channel from `i`. -/
  | marker (i j : P) : SnapshotStep P Q M

-- The event of the system that a step of the algorithm is, if it is one.
@[nolint docBlame]
def SnapshotStep.event? : SnapshotStep P Q M → Option (Event P Q M)
  | .event e => some e
  | _ => none

private theorem filterMap_event?_cons (μ : SnapshotStep P Q M)
    (σ : List (SnapshotStep P Q M)) :
    (μ :: σ).filterMap SnapshotStep.event? =
      μ.event?.toList ++ σ.filterMap SnapshotStep.event? := by
  cases μ <;> rfl

/-- **Termination of the Chandy–Lamport algorithm.** The algorithm has terminated in a state $A$
on a network $G$ when every process has recorded its state and, for every edge $i \to j$ of $G$,
process $j$ has received the marker from $i$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.3)][chandy1985snapshots]. -/
def SnapshotState.Terminated (A : SnapshotState P Q M) (net : Digraph P) : Prop :=
  (∀ p, (A.recorded p).isSome) ∧ ∀ i j, net.Adj i j → A.markerReceived i j = true

/-- **The recorded global state of the Chandy–Lamport algorithm.** The global state recorded in a
state $A$ of the algorithm gives each process the state it has recorded (its current state if it
has recorded none), and the channel from each process $i$ to each process $j$ the messages that
$j$ has recorded for it.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, §4)][chandy1985snapshots]. -/
def SnapshotState.recordedState (A : SnapshotState P Q M) : GlobalState P Q M :=
  ⟨fun p => (A.recorded p).getD (A.state p), A.chanRecord⟩

/-- **The initial state of the Chandy–Lamport algorithm.** Every process is in its initial state,
every channel is empty, and no process has recorded its state, recorded a message or received a
marker.

Source: introduced here, for the marker algorithm of [K. M. Chandy and L. Lamport, *Distributed
snapshots: determining global states of distributed systems* (§3.2)][chandy1985snapshots]. -/
def System.snapshotInitial (sys : System P Q M) : SnapshotState P Q M :=
  ⟨sys.init, fun _ _ => [], fun _ => none, fun _ _ => [], fun _ _ => false⟩

variable [DecidableEq P]

-- Process `p` records its current state and adds a marker at the tail of its channel to every
-- process `j` with an edge `p → j` of the network.
@[nolint docBlame]
def SnapshotState.recordAt (A : SnapshotState P Q M) (net : Digraph P) [DecidableRel net.Adj]
    (p : P) : SnapshotState P Q M :=
  { A with
    recorded := Function.update A.recorded p (some (A.state p))
    chan := fun i j => if i = p ∧ net.Adj p j then A.chan i j ++ [none] else A.chan i j }

-- The state after an event `e` of the system: the state of its process and the channel it uses
-- change as in the system, and its process records a message it receives from `i` after
-- recording its state and before receiving the marker from `i`.
@[nolint docBlame]
def SnapshotState.applyEvent (A : SnapshotState P Q M) (e : Event P Q M) : SnapshotState P Q M :=
  { A with
    state := Function.update A.state e.proc e.post
    chan := fun i j =>
      match e.act with
      | .internal => A.chan i j
      | .send k m => if i = e.proc ∧ j = k then A.chan i j ++ [some m] else A.chan i j
      | .recv k _ => if i = k ∧ j = e.proc then (A.chan i j).tail else A.chan i j
    chanRecord := fun i j =>
      match e.act with
      | .recv k m =>
        if i = k ∧ j = e.proc ∧ (A.recorded j).isSome ∧ A.markerReceived i j = false then
          A.chanRecord i j ++ [m]
        else A.chanRecord i j
      | _ => A.chanRecord i j }

-- The marker at the head of the channel from `i` to `j` is removed, and `j` notes that it has
-- received the marker from `i`.
@[nolint docBlame]
def SnapshotState.removeMarker (B : SnapshotState P Q M) (i j : P) : SnapshotState P Q M :=
  { B with
    chan := fun a b => if a = i ∧ b = j then (B.chan a b).tail else B.chan a b
    markerReceived := fun a b => if a = i ∧ b = j then true else B.markerReceived a b }

/-- **The Chandy–Lamport snapshot algorithm.** The transition system of a FIFO system with the
Chandy–Lamport algorithm superimposed on it has three kinds of steps.

* An event $e$ of a process $p$ of the system can occur when the state of $p$ is the state of $p$
  before $e$ and, if $e$ receives a message $m$ along the channel from a process $i$, that channel
  has $m$ (not a marker) at its head. It changes the state of $p$ and that channel as in the
  system. If $e$ receives $m$ from $i$ after $p$ has recorded its state and before $p$ has received
  the marker from $i$, then $p$ also records $m$ for the channel from $i$, after the messages it has
  recorded for it so far.
* A process $p$ that has not recorded its state can record it spontaneously: it records its
  current state and adds a marker at the tail of its channel to every process $j$ with an edge
  $p \to j$ of the network.
* A process $j$ can receive a marker at the head of the channel from a process $i$: if $j$ has not
  recorded its state, it first records it, as above; then the marker is removed from the channel
  and $j$ notes that it has received the marker from $i$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, marker-sending and marker-receiving rules)][chandy1985snapshots]. -/
def System.snapshotLTS (sys : System P Q M) [DecidableRel sys.net.Adj] :
    LTS (SnapshotState P Q M) (SnapshotStep P Q M) where
  Tr A s A' :=
    match s with
    | .event e =>
      e ∈ sys.events ∧ A.state e.proc = e.pre ∧
        (∀ i m, e.act = .recv i m → (A.chan i e.proc).head? = some (some m)) ∧
        A' = A.applyEvent e
    | .record p => A.recorded p = none ∧ A' = A.recordAt sys.net p
    | .marker i j =>
      (A.chan i j).head? = some none ∧
        A' = (if (A.recorded j).isSome then A else A.recordAt sys.net j).removeMarker i j

/-! ### Runs of the algorithm -/

section SnapshotRuns

variable {sys : System P Q M}

private theorem applyEvent_chan (A : SnapshotState P Q M) (e : Event P Q M) (i j : P) :
    (A.applyEvent e).chan i j =
      if (e.recvOn i j).isSome then (A.chan i j).tail
      else A.chan i j ++ ((e.sentOn i j).map some).toList := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | internal => simp [SnapshotState.applyEvent, Event.recvOn, Event.sentOn]
  | send k m =>
    simp only [SnapshotState.applyEvent, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all
  | recv k m =>
    simp only [SnapshotState.applyEvent, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all

private theorem applyEvent_chanRecord (A : SnapshotState P Q M) (e : Event P Q M) (i j : P) :
    (A.applyEvent e).chanRecord i j =
      if (A.recorded j).isSome ∧ A.markerReceived i j = false then
        A.chanRecord i j ++ (e.recvOn i j).toList
      else A.chanRecord i j := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | recv k m =>
    simp only [SnapshotState.applyEvent, Event.recvOn]
    split_ifs <;> simp_all
  | _ => simp [SnapshotState.applyEvent, Event.recvOn]

private theorem sentOn_eq_none_of_recvOn {e : Event P Q M} {i j : P} {m : M}
    (h : e.recvOn i j = some m) : e.sentOn i j = none := by
  rcases e with ⟨p, s, s', a⟩
  cases a <;> simp_all [Event.recvOn, Event.sentOn]

private theorem act_of_recvOn {e : Event P Q M} {i j : P} {m : M} (h : e.recvOn i j = some m) :
    e.act = .recv i m ∧ e.proc = j := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | recv k m' =>
    simp only [Event.recvOn] at h
    split_ifs at h with hk
    obtain ⟨rfl, rfl⟩ := hk
    cases h
    exact ⟨rfl, rfl⟩
  | _ => simp [Event.recvOn] at h

-- Bookkeeping for a run of the algorithm whose events so far are `u`: `rec p` is the number of
-- these events before `p` recorded its state, if it has; a channel carries a marker exactly when
-- its sender has recorded and the marker has not been received; and the recorded channel states
-- are the messages received after the receiver recorded and before the marker.
private structure Inv (sys : System P Q M) (ι φ : ℕ) (A : SnapshotState P Q M)
    (u : List (Event P Q M)) (rec : P → Option ℕ) : Prop where
  valid : Valid sys sys.initial u
  state : A.state = (run sys.initial u).state
  rec_none : ∀ p, rec p = none → A.recorded p = none
  rec_some : ∀ p a, rec p = some a → a ≤ u.length ∧ ι ≤ a ∧ a ≤ φ ∧
    A.recorded p = some ((run sys.initial (u.take a)).state p)
  plain : ∀ i j, (¬ sys.net.Adj i j ∨ rec i = none ∨ A.markerReceived i j = true) →
    A.chan i j = ((sent i j u).drop (received i j u).length).map some
  marked : ∀ i j a, sys.net.Adj i j → rec i = some a → A.markerReceived i j = false →
    ∃ L₁ L₂, A.chan i j = L₁.map some ++ none :: L₂.map some ∧
      L₁ ++ L₂ = (sent i j u).drop (received i j u).length ∧
      (received i j u).length + L₁.length = (sent i j (u.take a)).length
  done : ∀ i j, A.markerReceived i j = true → sys.net.Adj i j ∧ ∃ k a a', k ≤ u.length ∧
    rec i = some a ∧ rec j = some a' ∧ a' ≤ k ∧
    (received i j (u.take k)).length = (sent i j (u.take a)).length ∧
    A.chanRecord i j = (received i j (u.take k)).drop (received i j (u.take a')).length
  collecting : ∀ i j, A.markerReceived i j = false →
    A.chanRecord i j = match rec j with
      | none => []
      | some a' => (received i j u).drop (received i j (u.take a')).length

variable {ι φ : ℕ}

private theorem received_prefix_sent {u : List (Event P Q M)} (h : Valid sys sys.initial u)
    (i j : P) : received i j u <+: sent i j u := by
  simpa [System.initial] using (run_chan h i j).1

private theorem run_initial_chan {u : List (Event P Q M)} (h : Valid sys sys.initial u)
    (i j : P) : (run sys.initial u).chan i j = (sent i j u).drop (received i j u).length := by
  simpa [System.initial] using (run_chan h i j).2

private theorem received_take_length_le (u : List (Event P Q M)) (a : ℕ) (i j : P) :
    (received i j (u.take a)).length ≤ (received i j u).length :=
  ((List.take_prefix _ _).filterMap _).length_le

private theorem inv_initial : Inv sys ι φ sys.snapshotInitial [] (fun _ => none) where
  valid := trivial
  state := rfl
  rec_none := fun _ _ => rfl
  rec_some := fun _ _ h => by simp at h
  plain := fun _ _ _ => rfl
  marked := fun _ _ _ _ h => by simp at h
  done := fun _ _ h => by simp [System.snapshotInitial] at h
  collecting := fun _ _ _ => rfl

private theorem inv_event {A : SnapshotState P Q M} {u : List (Event P Q M)} {rec : P → Option ℕ}
    (h : Inv sys ι φ A u rec) {e : Event P Q M} (he : e ∈ sys.events)
    (hpre : A.state e.proc = e.pre)
    (hhead : ∀ i m, e.act = .recv i m → (A.chan i e.proc).head? = some (some m)) :
    Inv sys ι φ (A.applyEvent e) (u ++ [e]) rec := by
  have hpref := received_prefix_sent h.valid
  have hle : ∀ i j, (received i j u).length ≤ (sent i j u).length := fun i j =>
    (hpref i j).length_le
  have htake : ∀ a, a ≤ u.length → (u ++ [e]).take a = u.take a := fun a ha =>
    List.take_append_of_le_length ha
  -- the channel contents after the event
  have hchan : ∀ i j L, A.chan i j = L.map some ∨ (∃ L₁ L₂, A.chan i j =
      L₁.map some ++ none :: L₂.map some ∧ L₁ ++ L₂ = L) →
      L = (sent i j u).drop (received i j u).length →
      ∀ m, e.recvOn i j = some m → L.head? = some m := by
    rintro i j L hL rfl m hm
    obtain ⟨hact, rfl⟩ := act_of_recvOn hm
    have hh := hhead i m hact
    rcases hL with hL | ⟨L₁, L₂, hL, hL'⟩
    · rw [hL, List.head?_map] at hh
      simpa using hh
    · rw [hL] at hh
      cases L₁ with
      | nil => simp at hh
      | cons x L₁ =>
        simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at hh
        rw [← hL', List.cons_append, List.head?_cons, hh]
  refine ⟨?_, ?_, h.rec_none, ?_, ?_, ?_, ?_, ?_⟩
  · refine valid_concat.mpr ⟨h.valid, he, ?_, fun i m hact => ?_⟩
    · rw [← h.state]
      exact hpre
    · have hm : e.recvOn i e.proc = some m := (recvOn_of_act hact).1
      rw [run_initial_chan h.valid]
      by_cases hc : ¬ sys.net.Adj i e.proc ∨ rec i = none ∨ A.markerReceived i e.proc = true
      · exact hchan i e.proc _ (Or.inl (h.plain i e.proc hc)) rfl m hm
      · push Not at hc
        obtain ⟨hadj, hrec, hmr⟩ := hc
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hrec
        obtain ⟨L₁, L₂, hL, hL', -⟩ := h.marked i e.proc a hadj ha (by simpa using hmr)
        exact hchan i e.proc _ (Or.inr ⟨L₁, L₂, hL, hL'⟩) rfl m hm
  · funext p
    rw [run_concat, next_state, ← h.state]
    simp only [SnapshotState.applyEvent, Function.update_apply, eq_comm (a := p)]
  · intro p a ha
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.rec_some p a ha
    exact ⟨by simp; omega, h₂, h₃, by rw [htake a h₁]; exact h₄⟩
  · intro i j hc
    rw [applyEvent_chan, h.plain i j hc, sent_concat, received_concat]
    rcases hr : e.recvOn i j with _ | m
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
        List.append_nil]
      rw [List.drop_append_of_le_length (hle i j)]
      cases e.sentOn i j <;> simp
    · simp [sentOn_eq_none_of_recvOn hr, List.tail_drop]
  · intro i j a hadj ha hmr
    obtain ⟨L₁, L₂, hL, hL', hcnt⟩ := h.marked i j a hadj ha hmr
    have ha' := (h.rec_some i a ha).1
    rw [applyEvent_chan, sent_concat, received_concat, htake a ha']
    rcases hr : e.recvOn i j with _ | m
    · refine ⟨L₁, L₂ ++ (e.sentOn i j).toList, ?_, ?_, by simpa using hcnt⟩
      · cases e.sentOn i j <;> simp [hL]
      · rw [Option.toList_none, List.append_nil, List.drop_append_of_le_length (hle i j),
          ← List.append_assoc, hL']
    · have hh : L₁.head? = some m := by
        obtain ⟨hact, rfl⟩ := act_of_recvOn hr
        have := hhead i m hact
        rw [hL] at this
        cases L₁ with
        | nil => simp at this
        | cons x L₁ => simpa using this
      obtain ⟨L₁', rfl⟩ : ∃ L₁', L₁ = m :: L₁' := by
        cases L₁ with
        | nil => simp at hh
        | cons x L₁ =>
          simp only [List.head?_cons, Option.some.injEq] at hh
          exact ⟨L₁, by rw [hh]⟩
      refine ⟨L₁', L₂, by simp [hL], ?_, ?_⟩
      · rw [sentOn_eq_none_of_recvOn hr, Option.toList_none, List.append_nil, Option.toList_some,
          List.length_append, List.length_singleton, ← List.tail_drop, ← hL']
        rfl
      · simp only [Option.toList_some, List.length_append, List.length_singleton] at hcnt ⊢
        simp only [List.length_cons] at hcnt
        omega
  · intro i j hmr
    change A.markerReceived i j = true at hmr
    obtain ⟨hadj, k, a, a', hk, ha, ha', hak, hcnt, hrec⟩ := h.done i j hmr
    refine ⟨hadj, k, a, a', by simp; omega, ha, ha', hak, ?_, ?_⟩
    · rw [htake k hk, htake a (h.rec_some i a ha).1]
      exact hcnt
    · have hcr : (A.applyEvent e).chanRecord i j = A.chanRecord i j := by
        rw [applyEvent_chanRecord]
        simp [hmr]
      rw [hcr, hrec, htake k hk, htake a' (h.rec_some j a' ha').1]
  · intro i j hmr
    change A.markerReceived i j = false at hmr
    have hc := h.collecting i j hmr
    rw [applyEvent_chanRecord]
    rcases hrj : rec j with _ | a'
    · rw [hrj] at hc
      simp [h.rec_none j hrj, hc]
    · rw [hrj] at hc
      dsimp only at hc ⊢
      obtain ⟨ha', -, -, hrecj⟩ := h.rec_some j a' hrj
      rw [ite_eq_left (show (A.recorded j).isSome = true ∧ A.markerReceived i j = false from
        ⟨by simp [hrecj], hmr⟩), hc, received_concat, htake a' ha',
        List.drop_append_of_le_length (received_take_length_le u a' i j)]

variable [DecidableRel sys.net.Adj]

private theorem inv_recordAt {A : SnapshotState P Q M} {u : List (Event P Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {p : P} (hp : A.recorded p = none)
    (hι : ι ≤ u.length) (hφ : u.length ≤ φ) :
    Inv sys ι φ (A.recordAt sys.net p) u (Function.update rec p (some u.length)) := by
  have hrp : rec p = none := by
    by_contra hne
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
    rw [(h.rec_some p a ha).2.2.2] at hp
    exact Option.some_ne_none _ hp
  have hle : ∀ i j, (received i j u).length ≤ (sent i j u).length := fun i j =>
    (received_prefix_sent h.valid i j).length_le
  refine ⟨h.valid, h.state, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q hq
    by_cases hqp : q = p
    · subst hqp
      simp at hq
    · rw [Function.update_of_ne hqp] at hq
      simpa [SnapshotState.recordAt, Function.update_of_ne hqp] using h.rec_none q hq
  · intro q a hq
    by_cases hqp : q = p
    · subst hqp
      simp only [Function.update_self, Option.some.injEq] at hq
      subst hq
      refine ⟨le_rfl, hι, hφ, ?_⟩
      simp [SnapshotState.recordAt, h.state]
    · rw [Function.update_of_ne hqp] at hq
      obtain ⟨h₁, h₂, h₃, h₄⟩ := h.rec_some q a hq
      exact ⟨h₁, h₂, h₃, by simpa [SnapshotState.recordAt, Function.update_of_ne hqp] using h₄⟩
  · intro i j hc
    simp only [SnapshotState.recordAt]
    split_ifs with hij
    · obtain ⟨rfl, hadj⟩ := hij
      exfalso
      rcases hc with hc | hc | hc
      · exact hc hadj
      · simp at hc
      · obtain ⟨-, k, a, -, -, ha, -⟩ := h.done i j hc
        rw [hrp] at ha
        simp at ha
    · refine h.plain i j ?_
      by_cases hip : i = p
      · subst hip
        exact Or.inl (fun hadj => hij ⟨rfl, hadj⟩)
      · simpa [Function.update_of_ne hip, SnapshotState.recordAt] using hc
  · intro i j a hadj ha hmr
    simp only [SnapshotState.recordAt]
    by_cases hip : i = p
    · subst hip
      simp only [Function.update_self, Option.some.injEq] at ha
      subst ha
      refine ⟨(sent i j u).drop (received i j u).length, [], ?_, by simp, ?_⟩
      · rw [ite_eq_left ⟨rfl, hadj⟩, h.plain i j (Or.inr (Or.inl hrp))]
        simp
      · rw [List.take_length, List.length_drop]
        have := hle i j
        omega
    · rw [Function.update_of_ne hip] at ha
      rw [ite_eq_right (fun hc => hip hc.1)]
      exact h.marked i j a hadj ha hmr
  · intro i j hmr
    obtain ⟨hadj, k, a, a', hk, ha, ha', hak, hcnt, hrec⟩ := h.done i j hmr
    have hip : i ≠ p := fun hip => by rw [hip, hrp] at ha; simp at ha
    have hjp : j ≠ p := fun hjp => by rw [hjp, hrp] at ha'; simp at ha'
    exact ⟨hadj, k, a, a', hk, by rw [Function.update_of_ne hip]; exact ha,
      by rw [Function.update_of_ne hjp]; exact ha', hak, hcnt, hrec⟩
  · intro i j hmr
    have := h.collecting i j hmr
    by_cases hjp : j = p
    · subst hjp
      simp only [hrp] at this
      simp [SnapshotState.recordAt, this]
    · simpa [SnapshotState.recordAt, Function.update_of_ne hjp] using this

omit [DecidableRel sys.net.Adj] in
private theorem inv_removeMarker {A : SnapshotState P Q M} {u : List (Event P Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {i j : P}
    (hhead : (A.chan i j).head? = some none) (hj : (A.recorded j).isSome) :
    Inv sys ι φ (A.removeMarker i j) u rec := by
  -- the channel from `i` to `j` carries a marker at its head
  have hm : ¬ (¬ sys.net.Adj i j ∨ rec i = none ∨ A.markerReceived i j = true) := by
    intro hc
    rw [h.plain i j hc, List.head?_map] at hhead
    simp at hhead
  push Not at hm
  obtain ⟨hadj, hri, hmr⟩ := hm
  obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hri
  obtain ⟨L₁, L₂, hL, hL', hcnt⟩ := h.marked i j a hadj ha (by simpa using hmr)
  obtain rfl : L₁ = [] := by
    cases L₁ with
    | nil => rfl
    | cons x L₁ => rw [hL] at hhead; simp at hhead
  obtain ⟨a', ha'⟩ : ∃ a', rec j = some a' := by
    rcases hrj : rec j with _ | a'
    · rw [h.rec_none j hrj] at hj
      simp at hj
    · exact ⟨a', rfl⟩
  refine ⟨h.valid, h.state, h.rec_none, h.rec_some, ?_, ?_, ?_, ?_⟩
  · intro x y hc
    simp only [SnapshotState.removeMarker]
    split_ifs with hxy
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [hL, ← hL']
      simp
    · refine h.plain x y ?_
      simpa [SnapshotState.removeMarker, hxy] using hc
  · intro x y b hadj' hb hmr'
    have hxy : ¬ (x = i ∧ y = j) := fun hxy => by simp [SnapshotState.removeMarker, hxy] at hmr'
    have hmr'' : A.markerReceived x y = false := by
      simp only [SnapshotState.removeMarker] at hmr'
      rwa [ite_eq_right hxy] at hmr'
    simp only [SnapshotState.removeMarker, ite_eq_right hxy]
    exact h.marked x y b hadj' hb hmr''
  · intro x y hmr'
    by_cases hxy : x = i ∧ y = j
    · obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨hadj, u.length, a, a', le_rfl, ha, ha', (h.rec_some y a' ha').1, ?_, ?_⟩
      · rw [List.take_length]
        simpa using hcnt
      · have := h.collecting x y (by simpa using hmr)
        simp only [ha'] at this
        simp [SnapshotState.removeMarker, this]
    · have hmr'' : A.markerReceived x y = true := by
        simp only [SnapshotState.removeMarker] at hmr'
        rwa [ite_eq_right hxy] at hmr'
      simpa [SnapshotState.removeMarker, hxy] using h.done x y hmr''
  · intro x y hmr'
    have hxy : ¬ (x = i ∧ y = j) := fun hxy => by simp [SnapshotState.removeMarker, hxy] at hmr'
    have hmr'' : A.markerReceived x y = false := by
      simp only [SnapshotState.removeMarker] at hmr'
      rwa [ite_eq_right hxy] at hmr'
    simpa [SnapshotState.removeMarker] using h.collecting x y hmr''

-- Every finite run of the algorithm keeps the bookkeeping, as long as each recording step and
-- each receipt of a marker comes after between `ι` and `φ` events of the system.
private theorem inv_run {σ : List (SnapshotStep P Q M)} {A₀ A : SnapshotState P Q M}
    {As : List (SnapshotState P Q M)} (hrun : sys.snapshotLTS.Execution A₀ σ A As)
    {u : List (Event P Q M)} {rec : P → Option ℕ} (h : Inv sys ι φ A₀ u rec)
    (hsteps : ∀ σ₁ s σ₂, σ = σ₁ ++ s :: σ₂ → s.event? = none →
      ι ≤ u.length + (σ₁.filterMap SnapshotStep.event?).length ∧
        u.length + (σ₁.filterMap SnapshotStep.event?).length ≤ φ) :
    ∃ rec', Inv sys ι φ A (u ++ σ.filterMap SnapshotStep.event?) rec' := by
  induction hrun generalizing u rec with
  | refl => exact ⟨rec, by simpa using h⟩
  | @stepL A₀ A₁ A μ μs As htr hex ih =>
    have hshift : ∀ (σ₁ : List (SnapshotStep P Q M)) s σ₂, μs = σ₁ ++ s :: σ₂ →
        s.event? = none → ι ≤ (u ++ μ.event?.toList).length +
          (σ₁.filterMap SnapshotStep.event?).length ∧
          (u ++ μ.event?.toList).length + (σ₁.filterMap SnapshotStep.event?).length ≤ φ := by
      intro σ₁ s σ₂ hμs hs
      have := hsteps (μ :: σ₁) s σ₂ (by rw [hμs]; rfl) hs
      rw [filterMap_event?_cons, List.length_append] at this
      rw [List.length_append]
      omega
    have h0 : μ.event? = none → ι ≤ u.length ∧ u.length ≤ φ := fun hμ => by
      simpa using hsteps [] μ μs rfl hμ
    rw [filterMap_event?_cons, ← List.append_assoc]
    cases μ with
    | event e =>
      obtain ⟨he, hpre, hhead, rfl⟩ := htr
      exact ih (inv_event h he hpre hhead) hshift
    | record p =>
      obtain ⟨hp, rfl⟩ := htr
      obtain ⟨hι, hφ⟩ := h0 rfl
      exact ih (by simpa [SnapshotStep.event?] using inv_recordAt h hp hι hφ) hshift
    | marker i j =>
      obtain ⟨hhead, rfl⟩ := htr
      obtain ⟨hι, hφ⟩ := h0 rfl
      have hstep : ∃ rec₁, Inv sys ι φ ((if (A₀.recorded j).isSome then A₀ else
          A₀.recordAt sys.net j).removeMarker i j) u rec₁ := by
        by_cases hj : (A₀.recorded j).isSome
        · exact ⟨rec, by simpa [hj] using inv_removeMarker h hhead hj⟩
        · have hjn : A₀.recorded j = none := by simpa using hj
          refine ⟨Function.update rec j (some u.length), ?_⟩
          rw [ite_eq_right hj]
          refine inv_removeMarker (inv_recordAt h hjn hι hφ) ?_ (by simp [SnapshotState.recordAt])
          simp only [SnapshotState.recordAt]
          split_ifs
          · obtain ⟨x, t, hx⟩ : ∃ x t, A₀.chan i j = x :: t := by
              cases hc : A₀.chan i j with
              | nil => rw [hc] at hhead; simp at hhead
              | cons x t => exact ⟨x, t, rfl⟩
            rw [hx] at hhead ⊢
            simpa using hhead
          · exact hhead
      obtain ⟨rec₁, h₁⟩ := hstep
      have h₂ : Inv sys ι φ ((if (A₀.recorded j).isSome then A₀ else
          A₀.recordAt sys.net j).removeMarker i j)
          (u ++ (SnapshotStep.marker (Q := Q) (M := M) i j).event?.toList) rec₁ := by
        simpa [SnapshotStep.event?] using h₁
      exact ih h₂ hshift

end SnapshotRuns


/-- **Correctness of the Chandy–Lamport snapshot algorithm.** Consider a FIFO system whose
processes are connected by the channels $i \to j$ of a network $G$, and a run of the system with
the Chandy–Lamport algorithm superimposed on it, from its initial state through a finite sequence
of steps to a state $A$ in which the algorithm has terminated: every process has recorded its
state and, for every channel $i \to j$ of $G$, process $j$ has received the marker from $i$. Let
$\mathit{seq} = (e_0, \dots, e_{n-1})$ be the events of the system among these steps, in order,
and let $\iota \le \varphi \le n$ be such that each recording step and each receipt of a marker
comes after at least $\iota$ and at most $\varphi$ of these events. Then $\mathit{seq}$ is a
computation of the system, with global states $S_0, \dots, S_n$, and there is a computation
$\mathit{seq}' = (e'_0, \dots, e'_{n-1})$, with global states $S'_0, \dots, S'_n$ and
$S'_n = S_n$, such that

* $e'_i = e_i$ for $i < \iota$ and for $i \ge \varphi$, and $e'_\iota, \dots, e'_{\varphi - 1}$ is a
  permutation of $e_\iota, \dots, e_{\varphi - 1}$;
* $S'_i = S_i$ for $i \le \iota$ and for $i \ge \varphi$;
* $S'_k = S^*$ for some $k$ with $\iota \le k \le \varphi$, where $S^*$ is the recorded global
  state: each process is in the state it recorded and, for all processes $i$ and $j$, the channel
  from $i$ to $j$ holds the messages that $j$ received from $i$ after recording its state and
  before receiving the marker from $i$.

Moreover, $S^*$ is reachable from $S_\iota$, and $S_\varphi$ from $S^*$, by events of the system;
and every predicate on global states that is preserved by each event of the system, if it holds in
$S^*$, holds in $S_\varphi$, and if it holds in $S_\iota$, holds in $S^*$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, §4 Theorem 1, §5)][chandy1985snapshots]. -/
theorem snapshot_correct (sys : System P Q M) [DecidableRel sys.net.Adj]
    {σ : List (SnapshotStep P Q M)} {A : SnapshotState P Q M} {As : List (SnapshotState P Q M)}
    (hrun : sys.snapshotLTS.Execution sys.snapshotInitial σ A As) (hterm : A.Terminated sys.net)
    {ι φ : ℕ} (hιφ : ι ≤ φ) (hφ : φ ≤ (σ.filterMap SnapshotStep.event?).length)
    (hsteps : ∀ σ₁ s σ₂, σ = σ₁ ++ s :: σ₂ → s.event? = none →
      ι ≤ (σ₁.filterMap SnapshotStep.event?).length ∧
        (σ₁.filterMap SnapshotStep.event?).length ≤ φ) :
    ∃ S Ss, sys.IsComputation (σ.filterMap SnapshotStep.event?) S Ss ∧
      ∃ seq' Ss', sys.IsComputation seq' S Ss' ∧
        seq'.take ι = (σ.filterMap SnapshotStep.event?).take ι ∧
        seq'.drop φ = (σ.filterMap SnapshotStep.event?).drop φ ∧
        ((seq'.take φ).drop ι).Perm (((σ.filterMap SnapshotStep.event?).take φ).drop ι) ∧
        (∀ n, n ≤ ι ∨ φ ≤ n → Ss'[n]? = Ss[n]?) ∧
        (∃ k, ι ≤ k ∧ k ≤ φ ∧ Ss'[k]? = some A.recordedState) ∧
        (∀ T, Ss[ι]? = some T → ∃ μs, sys.lts.MTr T μs A.recordedState) ∧
        (∀ T, Ss[φ]? = some T → ∃ μs, sys.lts.MTr A.recordedState μs T) ∧
        ∀ y : GlobalState P Q M → Prop, (∀ X e X', sys.lts.Tr X e X' → y X → y X') →
          (y A.recordedState → ∀ T, Ss[φ]? = some T → y T) ∧
          (∀ T, Ss[ι]? = some T → y T → y A.recordedState) := by
  set seq := σ.filterMap SnapshotStep.event? with hseq
  obtain ⟨rec, h⟩ := inv_run hrun (inv_initial (sys := sys) (ι := ι) (φ := φ))
    (by simpa using hsteps)
  rw [List.nil_append, ← hseq] at h
  have hrec : ∀ p, rec p = some ((rec p).getD 0) := by
    intro p
    rcases hrp : rec p with _ | a
    · have := hterm.1 p
      rw [h.rec_none p hrp] at this
      simp at this
    · rfl
  have hrs := fun p => h.rec_some p _ (hrec p)
  -- the marker receipt points, with the recorded channel states
  have hmk : ∀ i j, ∃ k, (rec j).getD 0 ≤ k ∧
      (received i j (seq.take k)).length = (sent i j (seq.take ((rec i).getD 0))).length ∧
      A.chanRecord i j = (received i j (seq.take k)).drop
        (received i j (seq.take ((rec j).getD 0))).length := by
    intro i j
    by_cases hadj : sys.net.Adj i j
    · obtain ⟨-, k, a, a', -, ha, ha', hak, hcnt, hcr⟩ := h.done i j (hterm.2 i j hadj)
      refine ⟨k, by simpa [ha'] using hak, by simpa [ha] using hcnt, by simpa [ha'] using hcr⟩
    · have hsp : sent i j seq <+: [] := by rw [sent_eq_nil_of_not_adj h.valid hadj]
      have hr : ∀ x, received i j (seq.take x) = [] := fun x =>
        List.prefix_nil.mp (((((List.take_prefix x seq).filterMap _)).trans
          (received_prefix_sent h.valid i j)).trans hsp)
      have hs' : ∀ x, sent i j (seq.take x) = [] := fun x =>
        List.prefix_nil.mp (((List.take_prefix x seq).filterMap _).trans hsp)
      have hr' : received i j seq = [] := by simpa using hr seq.length
      have hmr : A.markerReceived i j = false := by
        by_contra hne
        exact hadj (h.done i j (by simpa using hne)).1
      have hc := h.collecting i j hmr
      rw [hrec j] at hc
      dsimp only at hc
      refine ⟨(rec j).getD 0, le_rfl, by rw [hr, hs'], ?_⟩
      rw [hc, hr', hr]
  choose mk hmk_le hfifo hcr using hmk
  obtain ⟨seq', hv', hlen', htakeι, hdropφ, hperm, hstates, k, hk₁, hk₂, hk⟩ :=
    exists_reordering h.valid (fun p => (rec p).getD 0) mk hιφ hφ (fun p => (hrs p).2.1)
      (fun p => (hrs p).2.2.1) hmk_le hfifo
  have hS : run sys.initial (seq'.take k) = A.recordedState := by
    rw [hk]
    refine GlobalState.ext ?_ ?_
    · funext p
      simp [SnapshotState.recordedState, (hrs p).2.2.2]
    · funext i j
      simp [SnapshotState.recordedState, hcr]
  have hfinal : run sys.initial seq' = run sys.initial seq := by
    have := hstates seq.length (Or.inr hφ)
    rwa [← hlen', List.take_length, hlen', List.take_length] at this
  have hget : ∀ n, n ≤ seq.length →
      ((List.range (seq.length + 1)).map fun n => run sys.initial (seq.take n))[n]? =
        some (run sys.initial (seq.take n)) := fun n hn => by
    simp [List.getElem?_range (show n < seq.length + 1 by omega)]
  have hget' : ∀ n, n ≤ seq.length →
      ((List.range (seq'.length + 1)).map fun n => run sys.initial (seq'.take n))[n]? =
        some (run sys.initial (seq'.take n)) := fun n hn => by
    simp [List.getElem?_range (show n < seq'.length + 1 by omega)]
  have hreach₁ : sys.lts.MTr (run sys.initial (seq.take ι)) ((seq'.drop ι).take (k - ι))
      A.recordedState := by
    rw [← hstates ι (Or.inl le_rfl), ← hS]
    exact mtr_take hv' hk₁
  have hreach₂ : sys.lts.MTr A.recordedState ((seq'.drop k).take (φ - k))
      (run sys.initial (seq.take φ)) := by
    rw [← hstates φ (Or.inr le_rfl), ← hS]
    exact mtr_take hv' hk₂
  refine ⟨run sys.initial seq, _, execution_iff.mpr ⟨h.valid, rfl, rfl⟩, seq', _,
    execution_iff.mpr ⟨hv', hfinal.symm, rfl⟩, htakeι, hdropφ, hperm, ?_, ⟨k, hk₁, hk₂, ?_⟩,
    ?_, ?_, fun y hy => ⟨?_, ?_⟩⟩
  · intro n hn
    by_cases hn' : n ≤ seq.length
    · rw [hget n hn', hget' n hn', hstates n hn]
    · rw [List.getElem?_eq_none (by simp [hlen']; omega),
        List.getElem?_eq_none (by simp; omega)]
  · rw [hget' k (hk₂.trans hφ), hS]
  · intro T hT
    rw [hget ι (hιφ.trans hφ), Option.some.injEq] at hT
    exact ⟨_, hT ▸ hreach₁⟩
  · intro T hT
    rw [hget φ hφ, Option.some.injEq] at hT
    exact ⟨_, hT ▸ hreach₂⟩
  · intro hyS T hT
    rw [hget φ hφ, Option.some.injEq] at hT
    exact hT ▸ preserves_of_mtr hy hreach₂ hyS
  · intro T hT hyT
    rw [hget ι (hιφ.trans hφ), Option.some.injEq] at hT
    exact preserves_of_mtr hy hreach₁ (hT ▸ hyT)

end Cslib.Distributed.ChandyLamport
