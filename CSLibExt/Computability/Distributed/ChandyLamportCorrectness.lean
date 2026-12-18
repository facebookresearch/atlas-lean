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
its correctness. A process records its state spontaneously or when it receives its first marker.
After recording, it sends one marker along each channel leading from it, before any further
message along that channel. The state it records for a channel leading to it is the sequence of
messages it receives along that channel after recording its state and before receiving the marker
along it.

* `SnapshotState`, `System.snapshotLTS`: the states of a FIFO system running the algorithm, with
  markers in transit along the channels, and its transition system.
* `SnapshotState.Terminated`, `SnapshotState.recordedState`: termination, and the recorded
  global state.
* `snapshot_correct`: Theorem 1 of Chandy and Lamport. In a run that ends with the algorithm
  terminated, the events of the system form a computation, and a computation that permutes the
  events between the initiation and the termination of the algorithm passes through the recorded
  global state. So the recorded state is reachable from the global state at initiation, and the
  global state at termination is reachable from it: a stable property that holds at initiation
  holds in the recorded state, and one that holds in the recorded state holds at termination.

## Implementation notes

The steps of the algorithm (`SnapshotStep`) are a helper type without a page of its own: events
of the system, spontaneous recordings, the sending of the marker along a channel, and the receipt
of the marker at the head of a channel. Termination is assumed rather than derived: in the source
(§3.3), a strongly connected network, along which every marker is received in finite time,
ensures that every process records its state once some process has recorded its own.

## References

* [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of distributed
  systems* (§3, §4, §5)][chandy1985snapshots]
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

variable {P C Q M : Type*}

/-! ### The Chandy–Lamport snapshot algorithm -/

/-- **States of a FIFO system running the Chandy–Lamport algorithm.** Such a state gives the
state of every process; for every channel $c$, the items in transit along $c$, oldest first, each
a message or a marker; the state that each process has recorded, if it has recorded one; for every
channel $c$, the messages recorded for $c$; and whether the marker along $c$ has been sent and
whether it has been received.

Source: introduced here, for the marker algorithm of [K. M. Chandy and L. Lamport, *Distributed
snapshots: determining global states of distributed systems* (§3.2)][chandy1985snapshots]. -/
@[ext]
structure SnapshotState (P C Q M : Type*) where
  /-- The state of each process. -/
  state : P → Q
  /-- `chan c` lists the items in transit along `c`, oldest first: `some m` is the message `m`
  and `none` is a marker. -/
  chan : C → List (Option M)
  /-- The state recorded by each process, if it has recorded one. -/
  recorded : P → Option Q
  /-- `chanRecord c` lists the messages recorded for the channel `c`. -/
  chanRecord : C → List M
  /-- `markerSent c` says whether the marker along `c` has been sent. -/
  markerSent : C → Bool
  /-- `markerReceived c` says whether the marker along `c` has been received. -/
  markerReceived : C → Bool

-- The steps of the algorithm: an event of the system, the spontaneous recording of its state by
-- the process `p`, the sending of the marker along the channel `c`, and the receipt of the marker
-- at the head of the channel `c`.
@[nolint docBlame]
inductive SnapshotStep (P C Q M : Type*) where
  /-- An event. -/
  | event (e : Event P C Q M) : SnapshotStep P C Q M
  /-- The process `p` records its state spontaneously. -/
  | record (p : P) : SnapshotStep P C Q M
  /-- The marker is sent along the channel `c`. -/
  | sendMarker (c : C) : SnapshotStep P C Q M
  /-- The marker at the head of the channel `c` is received. -/
  | receiveMarker (c : C) : SnapshotStep P C Q M

-- The event of the system that a step of the algorithm is, if it is one.
@[nolint docBlame]
def SnapshotStep.event? : SnapshotStep P C Q M → Option (Event P C Q M)
  | .event e => some e
  | _ => none

private theorem filterMap_event?_cons (μ : SnapshotStep P C Q M)
    (σ : List (SnapshotStep P C Q M)) :
    (μ :: σ).filterMap SnapshotStep.event? =
      μ.event?.toList ++ σ.filterMap SnapshotStep.event? := by
  cases μ <;> rfl

/-- **Termination of the Chandy–Lamport algorithm.** The algorithm has terminated in a state $A$
when every process has recorded its state and the marker along every channel has been received.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.3)][chandy1985snapshots]. -/
def SnapshotState.Terminated (A : SnapshotState P C Q M) : Prop :=
  (∀ p, (A.recorded p).isSome) ∧ ∀ c, A.markerReceived c = true

/-- **The recorded global state of the Chandy–Lamport algorithm.** The global state recorded in a
state $A$ of the algorithm gives each process the state it has recorded (its current state if it
has recorded none), and each channel the messages recorded for it.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, §4)][chandy1985snapshots]. -/
def SnapshotState.recordedState (A : SnapshotState P C Q M) : GlobalState P C Q M :=
  ⟨fun p => (A.recorded p).getD (A.state p), A.chanRecord⟩

/-- **The initial state of the Chandy–Lamport algorithm.** Every process is in its initial state,
every channel is empty, no process has recorded its state, no message has been recorded, and no
marker has been sent or received.

Source: introduced here, for the marker algorithm of [K. M. Chandy and L. Lamport, *Distributed
snapshots: determining global states of distributed systems* (§3.2)][chandy1985snapshots]. -/
def System.snapshotInitial (sys : System P C Q M) : SnapshotState P C Q M :=
  ⟨sys.init, fun _ => [], fun _ => none, fun _ => [], fun _ => false, fun _ => false⟩

variable [DecidableEq P] [DecidableEq C]

-- The process `p` records its current state.
@[nolint docBlame]
def SnapshotState.recordAt (A : SnapshotState P C Q M) (p : P) : SnapshotState P C Q M :=
  { A with recorded := Function.update A.recorded p (some (A.state p)) }

-- The marker is added at the tail of the channel `c`.
@[nolint docBlame]
def SnapshotState.addMarker (A : SnapshotState P C Q M) (c : C) : SnapshotState P C Q M :=
  { A with
    chan := Function.update A.chan c (A.chan c ++ [none])
    markerSent := Function.update A.markerSent c true }

-- The state after an event `e` of the system: the state of its process and the channel it uses
-- change as in the system, and a message it receives along a channel `c` after its process has
-- recorded its state and before the marker along `c` has been received is recorded for `c`.
@[nolint docBlame]
def SnapshotState.applyEvent (A : SnapshotState P C Q M) (e : Event P C Q M) :
    SnapshotState P C Q M :=
  { A with
    state := Function.update A.state e.proc e.post
    chan := fun c =>
      match e.act with
      | .internal => A.chan c
      | .send d m => if c = d then A.chan c ++ [some m] else A.chan c
      | .recv d _ => if c = d then (A.chan c).tail else A.chan c
    chanRecord := fun c =>
      match e.act with
      | .recv d m =>
        if c = d ∧ (A.recorded e.proc).isSome ∧ A.markerReceived c = false then
          A.chanRecord c ++ [m]
        else A.chanRecord c
      | _ => A.chanRecord c }

-- The marker at the head of the channel `c` is removed and noted as received.
@[nolint docBlame]
def SnapshotState.removeMarker (B : SnapshotState P C Q M) (c : C) : SnapshotState P C Q M :=
  { B with
    chan := Function.update B.chan c (B.chan c).tail
    markerReceived := Function.update B.markerReceived c true }

/-- **The Chandy–Lamport snapshot algorithm.** The transition system of a FIFO system with the
Chandy–Lamport algorithm superimposed on it has four kinds of steps.

* An event $e$ of a process $p$ of the system can occur when the state of $p$ is its state when
  $e$ starts; if $e$ receives a message $m$ along a channel $c$, then $c$ has $m$ (not a marker)
  at its head; and if $e$ sends a message along a channel $c$ after $p$ has recorded its state,
  then the marker along $c$ has been sent. It changes the state of $p$ and the channel it uses as
  an event of the system does. If $e$ receives $m$ along $c$ after $p$ has recorded its state and
  before the marker along $c$ has been received, then $m$ is also recorded for $c$, after the
  messages recorded for $c$ so far.
* A process that has not recorded its state can record its current state spontaneously.
* The marker along a channel $c$ can be sent once the process from which $c$ leads has recorded
  its state, if it has not been sent yet: it is added at the tail of $c$.
* The marker at the head of a channel $c$ can be received: if the process to which $c$ leads has
  not recorded its state, it first records its current state; then the marker is removed from $c$
  and noted as received.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, marker-sending and marker-receiving rules)][chandy1985snapshots]. -/
def System.snapshotLTS (sys : System P C Q M) :
    LTS (SnapshotState P C Q M) (SnapshotStep P C Q M) where
  Tr A s A' :=
    match s with
    | .event e =>
      e ∈ sys.events ∧ A.state e.proc = e.pre ∧
        (∀ c m, e.act = .recv c m → (A.chan c).head? = some (some m)) ∧
        (∀ c m, e.act = .send c m → (A.recorded e.proc).isSome → A.markerSent c = true) ∧
        A' = A.applyEvent e
    | .record p => A.recorded p = none ∧ A' = A.recordAt p
    | .sendMarker c =>
      (A.recorded (sys.src c)).isSome ∧ A.markerSent c = false ∧ A' = A.addMarker c
    | .receiveMarker c =>
      (A.chan c).head? = some none ∧
        A' = (if (A.recorded (sys.tgt c)).isSome then A else A.recordAt (sys.tgt c)).removeMarker c

/-! ### Runs of the algorithm -/

section SnapshotRuns

variable {sys : System P C Q M}

private theorem applyEvent_chan (A : SnapshotState P C Q M) (e : Event P C Q M) (c : C) :
    (A.applyEvent e).chan c =
      if (e.recvOn c).isSome then (A.chan c).tail
      else A.chan c ++ ((e.sentOn c).map some).toList := by
  rcases e with ⟨p, s, s', _ | ⟨d, m⟩ | ⟨d, m⟩⟩
  · simp [SnapshotState.applyEvent, Event.recvOn, Event.sentOn]
  · simp only [SnapshotState.applyEvent, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all
  · simp only [SnapshotState.applyEvent, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all

private theorem applyEvent_chanRecord (A : SnapshotState P C Q M) (e : Event P C Q M) (c : C) :
    (A.applyEvent e).chanRecord c =
      if (A.recorded e.proc).isSome ∧ A.markerReceived c = false then
        A.chanRecord c ++ (e.recvOn c).toList
      else A.chanRecord c := by
  rcases e with ⟨p, s, s', _ | ⟨d, m⟩ | ⟨d, m⟩⟩
  · simp [SnapshotState.applyEvent, Event.recvOn]
  · simp [SnapshotState.applyEvent, Event.recvOn]
  · simp only [SnapshotState.applyEvent, Event.recvOn]
    split_ifs <;> simp_all

-- Bookkeeping for a run of the algorithm whose events so far are `u`: `rec p` is the number of
-- these events before `p` recorded its state, if it has; a channel carries the marker exactly
-- when the marker has been sent and not received, and no message is sent along it between the
-- recording of its source and the sending of the marker; and the recorded channel states are the
-- messages received after the receiver recorded and before the marker.
private structure Inv (sys : System P C Q M) (ι φ : ℕ) (A : SnapshotState P C Q M)
    (u : List (Event P C Q M)) (rec : P → Option ℕ) : Prop where
  valid : sys.lts.MTr sys.initial u (run sys.initial u)
  state : A.state = (run sys.initial u).state
  rec_none : ∀ p, rec p = none → A.recorded p = none
  rec_some : ∀ p a, rec p = some a → a ≤ u.length ∧ ι ≤ a ∧ a ≤ φ ∧
    A.recorded p = some ((run sys.initial (u.take a)).state p)
  plain : ∀ c, (A.markerSent c = false ∨ A.markerReceived c = true) →
    A.chan c = ((sent c u).drop (received c u).length).map some
  unsent : ∀ c a, rec (sys.src c) = some a → A.markerSent c = false →
    (sent c u).length = (sent c (u.take a)).length
  marked : ∀ c, A.markerSent c = true → A.markerReceived c = false →
    ∃ a L₁ L₂, rec (sys.src c) = some a ∧ A.chan c = L₁.map some ++ none :: L₂.map some ∧
      L₁ ++ L₂ = (sent c u).drop (received c u).length ∧
      (received c u).length + L₁.length = (sent c (u.take a)).length
  done : ∀ c, A.markerReceived c = true → A.markerSent c = true ∧ ∃ k a a', k ≤ u.length ∧
    rec (sys.src c) = some a ∧ rec (sys.tgt c) = some a' ∧ a' ≤ k ∧
    (received c (u.take k)).length = (sent c (u.take a)).length ∧
    A.chanRecord c = (received c (u.take k)).drop (received c (u.take a')).length
  collecting : ∀ c, A.markerReceived c = false →
    A.chanRecord c = match rec (sys.tgt c) with
      | none => []
      | some a' => (received c u).drop (received c (u.take a')).length

variable {ι φ : ℕ}

private theorem received_prefix_sent {u : List (Event P C Q M)}
    (h : sys.lts.MTr sys.initial u (run sys.initial u)) (c : C) : received c u <+: sent c u := by
  simpa [System.initial] using (run_chan h c).1

private theorem run_initial_chan {u : List (Event P C Q M)}
    (h : sys.lts.MTr sys.initial u (run sys.initial u)) (c : C) :
    (run sys.initial u).chan c = (sent c u).drop (received c u).length := by
  simpa [System.initial] using (run_chan h c).2

private theorem rec_eq_some {A : SnapshotState P C Q M} {u : List (Event P C Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {p : P} (hp : (A.recorded p).isSome) :
    ∃ a, rec p = some a := by
  rcases hrp : rec p with _ | a
  · rw [h.rec_none p hrp] at hp
    simp at hp
  · exact ⟨a, rfl⟩

private theorem inv_initial : Inv sys ι φ sys.snapshotInitial [] (fun _ => none) where
  valid := LTS.MTr.refl
  state := rfl
  rec_none := fun _ _ => rfl
  rec_some := fun _ _ h => by simp at h
  plain := fun _ _ => rfl
  unsent := fun _ _ h => by simp at h
  marked := fun _ h => by simp [System.snapshotInitial] at h
  done := fun _ h => by simp [System.snapshotInitial] at h
  collecting := fun _ _ => rfl

private theorem inv_event {A : SnapshotState P C Q M} {u : List (Event P C Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {e : Event P C Q M} (he : e ∈ sys.events)
    (hpre : A.state e.proc = e.pre)
    (hhead : ∀ c m, e.act = .recv c m → (A.chan c).head? = some (some m))
    (hsend : ∀ c m, e.act = .send c m → (A.recorded e.proc).isSome → A.markerSent c = true) :
    Inv sys ι φ (A.applyEvent e) (u ++ [e]) rec := by
  have hle : ∀ c, (received c u).length ≤ (sent c u).length := fun c =>
    (received_prefix_sent h.valid c).length_le
  have htake : ∀ a, a ≤ u.length → (u ++ [e]).take a = u.take a := fun a ha =>
    List.take_append_of_le_length ha
  -- the message an event receives is at the head of the messages in transit
  have hchan : ∀ (c : C) (L : List M), A.chan c = L.map some ∨ (∃ L₁ L₂ : List M, A.chan c =
      L₁.map some ++ none :: L₂.map some ∧ L₁ ++ L₂ = L) →
      ∀ m, e.recvOn c = some m → L.head? = some m := by
    rintro c L hL m hm
    have hh := hhead c m (recvOn_eq_some_iff.mp hm)
    rcases hL with hL | ⟨L₁, L₂, hL, hL'⟩
    · rw [hL, List.head?_map] at hh
      simpa using hh
    · rw [hL] at hh
      cases L₁ with
      | nil => simp at hh
      | cons x L₁ =>
        simp only [List.map_cons, List.cons_append, List.head?_cons, Option.some.injEq] at hh
        rw [← hL', List.cons_append, List.head?_cons, hh]
  have hchan' : ∀ c m, e.recvOn c = some m →
      ((sent c u).drop (received c u).length).head? = some m := by
    intro c m hm
    by_cases hc : A.markerSent c = false ∨ A.markerReceived c = true
    · exact hchan c _ (Or.inl (h.plain c hc)) m hm
    · simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at hc
      obtain ⟨a, L₁, L₂, -, hL, hL', -⟩ := h.marked c hc.1 hc.2
      exact hchan c _ (Or.inr ⟨L₁, L₂, hL, hL'⟩) m hm
  refine ⟨?_, ?_, h.rec_none, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine mtr_concat_iff.mpr ⟨h.valid, he, ?_, fun c m hact => ?_⟩
    · rw [← h.state]
      exact hpre
    · rw [run_initial_chan h.valid]
      exact hchan' c m (recvOn_eq_some_iff.mpr hact)
  · funext p
    rw [run_concat, next_state, ← h.state]
    simp only [SnapshotState.applyEvent, Function.update_apply, eq_comm (a := p)]
  · intro p a ha
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.rec_some p a ha
    exact ⟨by simp; omega, h₂, h₃, by rw [htake a h₁]; exact h₄⟩
  · intro c hc
    rw [applyEvent_chan, h.plain c hc, sent_concat, received_concat]
    rcases hr : e.recvOn c with _ | m
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
        List.append_nil]
      rw [List.drop_append_of_le_length (hle c)]
      cases e.sentOn c <;> simp
    · simp [sentOn_eq_none_of_recvOn hr, List.tail_drop]
  · intro c a ha hms
    change A.markerSent c = false at hms
    have hs : e.sentOn c = none := by
      rcases hs : e.sentOn c with _ | m
      · rfl
      · have hact := sentOn_eq_some_iff.mp hs
        have hrecd : (A.recorded e.proc).isSome := by
          rw [← sys.src_eq_of_send e he c m hact, (h.rec_some _ a ha).2.2.2]
          rfl
        rw [hsend c m hact hrecd] at hms
        exact absurd hms (by decide)
    rw [sent_concat, hs, Option.toList_none, List.append_nil, htake a (h.rec_some _ a ha).1]
    exact h.unsent c a ha hms
  · intro c hms hmr
    change A.markerSent c = true at hms
    change A.markerReceived c = false at hmr
    obtain ⟨a, L₁, L₂, ha, hL, hL', hcnt⟩ := h.marked c hms hmr
    have ha' := (h.rec_some _ a ha).1
    refine ⟨a, ?_⟩
    rw [applyEvent_chan, sent_concat, received_concat, htake a ha']
    rcases hr : e.recvOn c with _ | m
    · refine ⟨L₁, L₂ ++ (e.sentOn c).toList, ha, ?_, ?_, by simpa using hcnt⟩
      · cases e.sentOn c <;> simp [hL]
      · rw [Option.toList_none, List.append_nil, List.drop_append_of_le_length (hle c),
          ← List.append_assoc, hL']
    · have hh : L₁.head? = some m := by
        have := hhead c m (recvOn_eq_some_iff.mp hr)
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
      refine ⟨L₁', L₂, ha, by simp [hL], ?_, ?_⟩
      · rw [sentOn_eq_none_of_recvOn hr, Option.toList_none, List.append_nil, Option.toList_some,
          List.length_append, List.length_singleton, ← List.tail_drop, ← hL']
        rfl
      · simp only [Option.toList_some, List.length_append, List.length_singleton] at hcnt ⊢
        simp only [List.length_cons] at hcnt
        omega
  · intro c hmr
    change A.markerReceived c = true at hmr
    obtain ⟨hms, k, a, a', hk, ha, ha', hak, hcnt, hrec⟩ := h.done c hmr
    refine ⟨hms, k, a, a', by simp; omega, ha, ha', hak, ?_, ?_⟩
    · rw [htake k hk, htake a (h.rec_some _ a ha).1]
      exact hcnt
    · have hcr : (A.applyEvent e).chanRecord c = A.chanRecord c := by
        rw [applyEvent_chanRecord]
        simp [hmr]
      rw [hcr, hrec, htake k hk, htake a' (h.rec_some _ a' ha').1]
  · intro c hmr
    change A.markerReceived c = false at hmr
    have hc := h.collecting c hmr
    rw [applyEvent_chanRecord, received_concat]
    rcases hrj : rec (sys.tgt c) with _ | a'
    · rw [hrj] at hc
      dsimp only at hc ⊢
      rcases hr : e.recvOn c with _ | m
      · simp [hc]
      · have htgt := sys.tgt_eq_of_recv e he c m (recvOn_eq_some_iff.mp hr)
        rw [ite_eq_right (by rw [← htgt, h.rec_none _ hrj]; simp), hc]
    · rw [hrj] at hc
      dsimp only at hc ⊢
      obtain ⟨ha', -, -, hrecj⟩ := h.rec_some _ a' hrj
      have hlen : (received c (u.take a')).length ≤ (received c u).length :=
        ((List.take_prefix a' u).filterMap _).length_le
      rw [htake a' ha', List.drop_append_of_le_length hlen, ← hc]
      rcases hr : e.recvOn c with _ | m
      · simp
      · have htgt := sys.tgt_eq_of_recv e he c m (recvOn_eq_some_iff.mp hr)
        rw [ite_eq_left ⟨by rw [← htgt, hrecj]; rfl, hmr⟩]

private theorem inv_recordAt {A : SnapshotState P C Q M} {u : List (Event P C Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {p : P} (hp : A.recorded p = none)
    (hι : ι ≤ u.length) (hφ : u.length ≤ φ) :
    Inv sys ι φ (A.recordAt p) u (Function.update rec p (some u.length)) := by
  have hrp : rec p = none := by
    by_contra hne
    obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hne
    rw [(h.rec_some p a ha).2.2.2] at hp
    exact Option.some_ne_none _ hp
  refine ⟨h.valid, h.state, ?_, ?_, h.plain, ?_, ?_, ?_, ?_⟩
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
  · intro c a ha hms
    by_cases hcp : sys.src c = p
    · rw [hcp, Function.update_self, Option.some.injEq] at ha
      subst ha
      rw [List.take_length]
    · rw [Function.update_of_ne hcp] at ha
      exact h.unsent c a ha hms
  · intro c hms hmr
    obtain ⟨a, L₁, L₂, ha, hL⟩ := h.marked c hms hmr
    have hcp : sys.src c ≠ p := fun hcp => by rw [hcp, hrp] at ha; simp at ha
    exact ⟨a, L₁, L₂, by rw [Function.update_of_ne hcp]; exact ha, hL⟩
  · intro c hmr
    obtain ⟨hms, k, a, a', hk, ha, ha', hak, hcnt, hrec⟩ := h.done c hmr
    have hip : sys.src c ≠ p := fun hip => by rw [hip, hrp] at ha; simp at ha
    have hjp : sys.tgt c ≠ p := fun hjp => by rw [hjp, hrp] at ha'; simp at ha'
    exact ⟨hms, k, a, a', hk, by rw [Function.update_of_ne hip]; exact ha,
      by rw [Function.update_of_ne hjp]; exact ha', hak, hcnt, hrec⟩
  · intro c hmr
    have := h.collecting c hmr
    by_cases hjp : sys.tgt c = p
    · rw [hjp, hrp] at this
      rw [hjp, Function.update_self]
      simp [SnapshotState.recordAt, this]
    · rw [Function.update_of_ne hjp]
      exact this

private theorem inv_addMarker {A : SnapshotState P C Q M} {u : List (Event P C Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {c : C}
    (hsrc : (A.recorded (sys.src c)).isSome) (hms : A.markerSent c = false) :
    Inv sys ι φ (A.addMarker c) u rec := by
  obtain ⟨a, ha⟩ := rec_eq_some h hsrc
  have hmr : A.markerReceived c = false := by
    by_contra hne
    have := (h.done c (by simpa using hne)).1
    rw [hms] at this
    exact Bool.false_ne_true this
  refine ⟨h.valid, h.state, h.rec_none, h.rec_some, ?_, ?_, ?_, ?_, h.collecting⟩
  · intro d hd
    by_cases hdc : d = c
    · rw [hdc] at hd
      simp [SnapshotState.addMarker, hmr] at hd
    · simp only [SnapshotState.addMarker, Function.update_of_ne hdc] at hd ⊢
      exact h.plain d hd
  · intro d b hb hd
    by_cases hdc : d = c
    · rw [hdc] at hd
      simp [SnapshotState.addMarker] at hd
    · simp only [SnapshotState.addMarker, Function.update_of_ne hdc] at hd
      exact h.unsent d b hb hd
  · intro d hd hdr
    by_cases hdc : d = c
    · rw [hdc]
      refine ⟨a, (sent c u).drop (received c u).length, [], ha, ?_, by simp, ?_⟩
      · simp only [SnapshotState.addMarker, Function.update_self]
        rw [h.plain c (Or.inl hms)]
        simp
      · rw [List.length_drop, ← h.unsent c a ha hms]
        have := (received_prefix_sent h.valid c).length_le
        omega
    · simp only [SnapshotState.addMarker, Function.update_of_ne hdc] at hd hdr ⊢
      exact h.marked d hd hdr
  · intro d hd
    by_cases hdc : d = c
    · rw [hdc] at hd
      simp [SnapshotState.addMarker, hmr] at hd
    · simp only [SnapshotState.addMarker, Function.update_of_ne hdc] at hd ⊢
      exact h.done d hd

private theorem inv_removeMarker {A : SnapshotState P C Q M} {u : List (Event P C Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {c : C}
    (hhead : (A.chan c).head? = some none) (hj : (A.recorded (sys.tgt c)).isSome) :
    Inv sys ι φ (A.removeMarker c) u rec := by
  -- the channel carries the marker at its head
  have hm : ¬ (A.markerSent c = false ∨ A.markerReceived c = true) := by
    intro hc
    rw [h.plain c hc, List.head?_map] at hhead
    simp at hhead
  simp only [not_or, Bool.not_eq_false, Bool.not_eq_true] at hm
  obtain ⟨hms, hmr⟩ := hm
  obtain ⟨a, L₁, L₂, ha, hL, hL', hcnt⟩ := h.marked c hms hmr
  obtain rfl : L₁ = [] := by
    cases L₁ with
    | nil => rfl
    | cons x L₁ => rw [hL] at hhead; simp at hhead
  obtain ⟨a', ha'⟩ := rec_eq_some h hj
  refine ⟨h.valid, h.state, h.rec_none, h.rec_some, ?_, h.unsent, ?_, ?_, ?_⟩
  · intro d hd
    by_cases hdc : d = c
    · rw [hdc]
      simp only [SnapshotState.removeMarker, Function.update_self]
      rw [hL, ← hL']
      simp
    · simp only [SnapshotState.removeMarker, Function.update_of_ne hdc] at hd ⊢
      exact h.plain d hd
  · intro d hd hdr
    have hdc : d ≠ c := fun hdc => by
      rw [hdc] at hdr
      simp [SnapshotState.removeMarker] at hdr
    simp only [SnapshotState.removeMarker, Function.update_of_ne hdc] at hdr ⊢
    exact h.marked d hd hdr
  · intro d hd
    by_cases hdc : d = c
    · rw [hdc]
      refine ⟨hms, u.length, a, a', le_rfl, ha, ha', (h.rec_some _ a' ha').1, ?_, ?_⟩
      · rw [List.take_length]
        simpa using hcnt
      · have := h.collecting c hmr
        rw [ha'] at this
        dsimp only at this
        simp only [SnapshotState.removeMarker, List.take_length]
        exact this
    · simp only [SnapshotState.removeMarker, Function.update_of_ne hdc] at hd ⊢
      exact h.done d hd
  · intro d hd
    have hdc : d ≠ c := fun hdc => by
      rw [hdc] at hd
      simp [SnapshotState.removeMarker] at hd
    simp only [SnapshotState.removeMarker, Function.update_of_ne hdc] at hd
    exact h.collecting d hd

-- Every finite run of the algorithm keeps the bookkeeping, as long as each step of the
-- algorithm itself comes after between `ι` and `φ` events of the system.
private theorem inv_run {σ : List (SnapshotStep P C Q M)} {A₀ A : SnapshotState P C Q M}
    {As : List (SnapshotState P C Q M)} (hrun : sys.snapshotLTS.Execution A₀ σ A As)
    {u : List (Event P C Q M)} {rec : P → Option ℕ} (h : Inv sys ι φ A₀ u rec)
    (hsteps : ∀ σ₁ s σ₂, σ = σ₁ ++ s :: σ₂ → s.event? = none →
      ι ≤ u.length + (σ₁.filterMap SnapshotStep.event?).length ∧
        u.length + (σ₁.filterMap SnapshotStep.event?).length ≤ φ) :
    ∃ rec', Inv sys ι φ A (u ++ σ.filterMap SnapshotStep.event?) rec' := by
  induction hrun generalizing u rec with
  | refl => exact ⟨rec, by simpa using h⟩
  | @stepL A₀ A₁ A μ μs As htr hex ih =>
    have hshift : ∀ (σ₁ : List (SnapshotStep P C Q M)) s σ₂, μs = σ₁ ++ s :: σ₂ →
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
      obtain ⟨he, hpre, hhead, hsend, rfl⟩ := htr
      exact ih (inv_event h he hpre hhead hsend) hshift
    | record p =>
      obtain ⟨hp, rfl⟩ := htr
      obtain ⟨hι, hφ⟩ := h0 rfl
      exact ih (by simpa [SnapshotStep.event?] using inv_recordAt h hp hι hφ) hshift
    | sendMarker c =>
      obtain ⟨hsrc, hms, rfl⟩ := htr
      exact ih (by simpa [SnapshotStep.event?] using inv_addMarker h hsrc hms) hshift
    | receiveMarker c =>
      obtain ⟨hhead, rfl⟩ := htr
      obtain ⟨hι, hφ⟩ := h0 rfl
      have hstep : ∃ rec₁, Inv sys ι φ ((if (A₀.recorded (sys.tgt c)).isSome then A₀ else
          A₀.recordAt (sys.tgt c)).removeMarker c) u rec₁ := by
        by_cases hj : (A₀.recorded (sys.tgt c)).isSome
        · rw [ite_eq_left hj]
          exact ⟨rec, inv_removeMarker h hhead hj⟩
        · have hjn : A₀.recorded (sys.tgt c) = none := by simpa using hj
          rw [ite_eq_right hj]
          exact ⟨Function.update rec (sys.tgt c) (some u.length),
            inv_removeMarker (inv_recordAt h hjn hι hφ) hhead (by simp [SnapshotState.recordAt])⟩
      obtain ⟨rec₁, h₁⟩ := hstep
      have h₂ : Inv sys ι φ ((if (A₀.recorded (sys.tgt c)).isSome then A₀ else
          A₀.recordAt (sys.tgt c)).removeMarker c)
          (u ++ (SnapshotStep.receiveMarker (P := P) (Q := Q) (M := M) c).event?.toList) rec₁ := by
        simpa [SnapshotStep.event?] using h₁
      exact ih h₂ hshift

end SnapshotRuns

/-- **Correctness of the Chandy–Lamport snapshot algorithm.** Consider a FIFO system, whose
processes and channels need not be finite and whose channels need not form a strongly connected
network, and a run of the system with the Chandy–Lamport algorithm superimposed on it, from its
initial state through finitely many steps to a state $A$ in which the algorithm has terminated:
every process has recorded its state and the marker along every channel has been received. Let
$\mathit{seq} = (e_0, \dots, e_{n-1})$ be the events of the system among these steps, in order,
and let $\iota \le \varphi \le n$ be such that each step of the algorithm itself (a recording, or
the sending or receipt of a marker) comes after at least $\iota$ and at most $\varphi$ of these
events: for instance, $\iota$ can be the number of events before the first step of the algorithm,
when it is initiated, and $\varphi$ the number of events before its last step, when it terminates.
Then $\mathit{seq}$ is a computation of the system, with global states $S_0, \dots, S_n$, and there
is a computation $\mathit{seq}' = (e'_0, \dots, e'_{n-1})$, with global states
$S'_0, \dots, S'_n$ and $S'_n = S_n$, such that

* $e'_i = e_i$ for $i < \iota$ and for $i \ge \varphi$, and $e'_\iota, \dots, e'_{\varphi - 1}$ is a
  permutation of $e_\iota, \dots, e_{\varphi - 1}$;
* $S'_i = S_i$ for $i \le \iota$ and for $i \ge \varphi$;
* $S'_k = S^*$ for some $k$ with $\iota \le k \le \varphi$, where $S^*$ is the recorded global
  state: each process is in the state it recorded and each channel $c$ holds the messages that
  the process to which $c$ leads received along $c$ after recording its state and before receiving
  the marker along $c$.

Moreover, $S^*$ is reachable from $S_\iota$, and $S_\varphi$ from $S^*$, by events of the system;
and every predicate on global states that is preserved by every transition of the system (by every
event of the system that can occur), if it holds in $S^*$, holds in $S_\varphi$, and if it holds in
$S_\iota$, holds in $S^*$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, §4 Theorem 1, §5)][chandy1985snapshots], which is stated there for
finitely many processes and channels, with $\iota$ and $\varphi$ the numbers of events before the
algorithm is initiated and before it terminates. -/
theorem snapshot_correct (sys : System P C Q M)
    {σ : List (SnapshotStep P C Q M)} {A : SnapshotState P C Q M}
    {As : List (SnapshotState P C Q M)}
    (hrun : sys.snapshotLTS.Execution sys.snapshotInitial σ A As) (hterm : A.Terminated)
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
        (∀ T, Ss[ι]? = some T → sys.lts.CanReach T A.recordedState) ∧
        (∀ T, Ss[φ]? = some T → sys.lts.CanReach A.recordedState T) ∧
        ∀ y : GlobalState P C Q M → Prop, sys.lts.TrInv y →
          (y A.recordedState → ∀ T, Ss[φ]? = some T → y T) ∧
          (∀ T, Ss[ι]? = some T → y T → y A.recordedState) := by
  set seq := σ.filterMap SnapshotStep.event? with hseq
  obtain ⟨rec, h⟩ := inv_run hrun (inv_initial (sys := sys) (ι := ι) (φ := φ))
    (by simpa using hsteps)
  rw [List.nil_append, ← hseq] at h
  have hrec : ∀ p, rec p = some ((rec p).getD 0) := by
    intro p
    obtain ⟨a, ha⟩ := rec_eq_some h (hterm.1 p)
    rw [ha]
    rfl
  have hrs := fun p => h.rec_some p _ (hrec p)
  -- the marker receipt points, with the recorded channel states
  have hmk : ∀ c, ∃ k, (rec (sys.tgt c)).getD 0 ≤ k ∧
      (received c (seq.take k)).length = (sent c (seq.take ((rec (sys.src c)).getD 0))).length ∧
      A.chanRecord c = (received c (seq.take k)).drop
        (received c (seq.take ((rec (sys.tgt c)).getD 0))).length := by
    intro c
    obtain ⟨-, k, a, a', -, ha, ha', hak, hcnt, hcr⟩ := h.done c (hterm.2 c)
    exact ⟨k, by simpa [ha'] using hak, by simpa [ha] using hcnt, by simpa [ha'] using hcr⟩
  choose mk hmk_le hfifo hcr using hmk
  obtain ⟨seq', hv', hlen', htakeι, hdropφ, hperm, hstates, k, hk₁, hk₂, hk⟩ :=
    exists_reordering h.valid (fun p => (rec p).getD 0) mk hιφ hφ (fun p => (hrs p).2.1)
      (fun p => (hrs p).2.2.1) hmk_le hfifo
  have hS : run sys.initial (seq'.take k) = A.recordedState := by
    rw [hk]
    refine GlobalState.ext ?_ ?_
    · funext p
      simp [SnapshotState.recordedState, (hrs p).2.2.2]
    · funext c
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
    exact mtr_take_drop hv' hk₁
  have hreach₂ : sys.lts.MTr A.recordedState ((seq'.drop k).take (φ - k))
      (run sys.initial (seq.take φ)) := by
    rw [← hstates φ (Or.inr le_rfl), ← hS]
    exact mtr_take_drop hv' hk₂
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
    exact hT ▸ LTS.mtrInv_of_trInv hy _ _ _ hreach₂ hyS
  · intro T hT hyT
    rw [hget ι (hιφ.trans hφ), Option.some.injEq] at hT
    exact LTS.mtrInv_of_trInv hy _ _ _ hreach₁ (hT ▸ hyT)

end Cslib.Distributed.ChandyLamport
