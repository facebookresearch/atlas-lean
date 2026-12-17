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
# Correctness of the Chandy–Lamport snapshot algorithm

The model of distributed systems with reliable FIFO channels of Chandy and Lamport, and the
rearrangement of a computation that moves the events before each process's recording point ahead
of the events after it.

## References

* K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of distributed
  systems*, ACM Transactions on Computer Systems 3(1), 1985.
-/

@[expose] public section

namespace Cslib.Distributed.ChandyLamport

variable {P Q M : Type*}

/-- **Actions of events in a FIFO message-passing system.** An event of a process $p$ either
changes no channel, sends a message $m$ along the channel from $p$ to a process $j$, or receives a
message $m$ along the channel from a process $i$ to $p$. -/
inductive Action (P M : Type*) where
  /-- The event changes no channel. -/
  | internal : Action P M
  /-- The event sends the message `m` along the channel to `j`. -/
  | send (j : P) (m : M) : Action P M
  /-- The event receives the message `m` along the channel from `i`. -/
  | recv (i : P) (m : M) : Action P M

/-- **Events of a FIFO message-passing system.** An event is given by the process $p$ in which it
occurs, the state $s$ of $p$ immediately before it, the state $s'$ of $p$ immediately after it,
and its action: it changes no channel, sends a message along a channel directed away from $p$, or
receives a message along a channel directed towards $p$. -/
structure Event (P Q M : Type*) where
  /-- The process in which the event occurs. -/
  proc : P
  /-- The state of the process immediately before the event. -/
  pre : Q
  /-- The state of the process immediately after the event. -/
  post : Q
  /-- What the event does to the channels. -/
  act : Action P M

/-- **Global states of a FIFO message-passing system.** A global state gives the state of every
process $p$ and, for every ordered pair of processes $i, j$, the state of the channel from $i$ to
$j$: the sequence of messages sent along it and not yet received, oldest first. -/
@[ext]
structure GlobalState (P Q M : Type*) where
  /-- The state of each process. -/
  state : P → Q
  /-- `chan i j` lists the messages in transit from `i` to `j`, oldest first. -/
  chan : P → P → List M

namespace GlobalState

/-- **Events that can occur in a global state.** An event $e$ of a process $p$, from state $s$,
can occur in a global state $S$ if the state of $p$ in $S$ is $s$ and, if $e$ receives a message
$m$ along the channel from a process $i$ to $p$, the channel from $i$ to $p$ in $S$ has $m$ at its
head. -/
def CanOccur (S : GlobalState P Q M) (e : Event P Q M) : Prop :=
  S.state e.proc = e.pre ∧ ∀ i m, e.act = .recv i m → (S.chan i e.proc).head? = some m

variable [DecidableEq P]

/-- **The global state after an event.** The global state $\mathrm{next}(S, e)$ after an event
$e$ of a process $p$ in a global state $S$ agrees with $S$, except that the state of $p$ is the
state of $p$ after $e$, that if $e$ sends a message $m$ along the channel from $p$ to a process
$j$, then $m$ is added at the tail of that channel, and that if $e$ receives a message along the
channel from a process $i$ to $p$, then the message at the head of that channel is deleted. -/
def next (S : GlobalState P Q M) (e : Event P Q M) : GlobalState P Q M where
  state := Function.update S.state e.proc e.post
  chan i j :=
    match e.act with
    | .internal => S.chan i j
    | .send k m => if i = e.proc ∧ j = k then S.chan i j ++ [m] else S.chan i j
    | .recv k _ => if i = k ∧ j = e.proc then (S.chan i j).tail else S.chan i j

end GlobalState

/-- **FIFO message-passing systems.** A distributed system with reliable FIFO channels is given
by a directed network on its processes, whose edges are the channels, an initial state for each
process, and a set of events, in which every message is sent along a channel of the network. -/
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

/-- **The initial global state of a FIFO message-passing system.** Every process is in its
initial state and every channel is empty. -/
def initial (sys : System P Q M) : GlobalState P Q M :=
  ⟨sys.init, fun _ _ => []⟩

variable [DecidableEq P]

/-- **The transition system of a FIFO message-passing system.** An event $e$ takes a global state
$S$ to a global state $S'$ when $e$ is an event of the system, $e$ can occur in $S$, and
$S' = \mathrm{next}(S, e)$. -/
def lts (sys : System P Q M) : LTS (GlobalState P Q M) (Event P Q M) where
  Tr S e S' := e ∈ sys.events ∧ S.CanOccur e ∧ S' = S.next e

/-- **Computations of a FIFO message-passing system.** `sys.IsComputation seq S Ss` says that the
events $\mathit{seq} = (e_0, \dots, e_{n-1})$ form a computation with global states
$Ss = (S_0, \dots, S_n)$ and $S_n = S$: $S_0$ is the initial global state, and each $e_k$ is an
event of the system that can occur in $S_k$, with $S_{k+1} = \mathrm{next}(S_k, e_k)$. -/
def IsComputation (sys : System P Q M) (seq : List (Event P Q M)) (S : GlobalState P Q M)
    (Ss : List (GlobalState P Q M)) : Prop :=
  sys.lts.Execution sys.initial seq S Ss

end System

/-! ### Runs, and the state of a run in terms of its projections -/

section Runs

variable [DecidableEq P]

-- The message that an event sends along the channel from `i` to `j`, if any.
private def Event.sentOn (e : Event P Q M) (i j : P) : Option M :=
  match e.act with
  | .send k m => if i = e.proc ∧ j = k then some m else none
  | _ => none

-- The message that an event receives along the channel from `i` to `j`, if any.
private def Event.recvOn (e : Event P Q M) (i j : P) : Option M :=
  match e.act with
  | .recv k m => if i = k ∧ j = e.proc then some m else none
  | _ => none

-- The messages sent along the channel from `i` to `j` by the events of `l`, in order.
private def sent (i j : P) (l : List (Event P Q M)) : List M :=
  l.filterMap (Event.sentOn · i j)

-- The messages received along the channel from `i` to `j` by the events of `l`, in order.
private def received (i j : P) (l : List (Event P Q M)) : List M :=
  l.filterMap (Event.recvOn · i j)

-- The global state reached from `S` by applying the events of `l` in order.
private def run (S : GlobalState P Q M) (l : List (Event P Q M)) : GlobalState P Q M :=
  l.foldl GlobalState.next S

-- The events of `l` can be applied in order from `S`.
private def Valid (sys : System P Q M) : GlobalState P Q M → List (Event P Q M) → Prop
  | _, [] => True
  | S, e :: l => e ∈ sys.events ∧ S.CanOccur e ∧ Valid sys (S.next e) l

variable {sys : System P Q M}

private theorem run_append (S : GlobalState P Q M) (l₁ l₂ : List (Event P Q M)) :
    run S (l₁ ++ l₂) = run (run S l₁) l₂ := by
  simp [run, List.foldl_append]

private theorem run_concat (S : GlobalState P Q M) (l : List (Event P Q M)) (e : Event P Q M) :
    run S (l ++ [e]) = (run S l).next e := by
  simp [run, List.foldl_append]

private theorem valid_append {S : GlobalState P Q M} {l₁ l₂ : List (Event P Q M)} :
    Valid sys S (l₁ ++ l₂) ↔ Valid sys S l₁ ∧ Valid sys (run S l₁) l₂ := by
  induction l₁ generalizing S with
  | nil => simp [Valid, run]
  | cons e l ih =>
    simp only [List.cons_append, Valid, ih, run, List.foldl_cons]
    tauto

private theorem valid_concat {S : GlobalState P Q M} {l : List (Event P Q M)} {e : Event P Q M} :
    Valid sys S (l ++ [e]) ↔ Valid sys S l ∧ e ∈ sys.events ∧ (run S l).CanOccur e := by
  rw [valid_append]
  simp [Valid]

private theorem map_range_run_cons (S : GlobalState P Q M) (e : Event P Q M)
    (l : List (Event P Q M)) :
    (List.range ((e :: l).length + 1)).map (fun n => run S ((e :: l).take n)) =
      S :: (List.range (l.length + 1)).map (fun n => run (S.next e) (l.take n)) := by
  rw [List.length_cons, List.range_succ_eq_map]
  simp [run, Function.comp_def]

private theorem execution_iff {S T : GlobalState P Q M} {l : List (Event P Q M)}
    {Ss : List (GlobalState P Q M)} :
    sys.lts.Execution S l T Ss ↔
      Valid sys S l ∧ T = run S l ∧
        Ss = (List.range (l.length + 1)).map fun n => run S (l.take n) := by
  induction l generalizing S Ss with
  | nil =>
    constructor
    · rintro ⟨⟩
      simp [Valid, run]
    · rintro ⟨-, rfl, rfl⟩
      simpa [run] using LTS.Execution.refl (lts := sys.lts) _
  | cons e l ih =>
    constructor
    · rintro (_ | ⟨⟨he, hocc, rfl⟩, hex⟩)
      obtain ⟨hv, rfl, rfl⟩ := ih.mp hex
      exact ⟨⟨he, hocc, hv⟩, rfl, (map_range_run_cons S e l).symm⟩
    · rintro ⟨⟨he, hocc, hv⟩, rfl, rfl⟩
      rw [map_range_run_cons]
      exact LTS.Execution.stepL ⟨he, hocc, rfl⟩ (ih.mpr ⟨hv, rfl, rfl⟩)

private theorem mem_events_of_valid {S : GlobalState P Q M} {l : List (Event P Q M)}
    (h : Valid sys S l) : ∀ e ∈ l, e ∈ sys.events := by
  induction l generalizing S with
  | nil => simp
  | cons e l ih =>
    rintro x (_ | ⟨_, hx⟩)
    · exact h.1
    · exact ih h.2.2 x hx

private theorem next_state (S : GlobalState P Q M) (e : Event P Q M) (p : P) :
    (S.next e).state p = if e.proc = p then e.post else S.state p := by
  simp only [GlobalState.next, Function.update_apply, eq_comm (a := p)]

private theorem next_chan (S : GlobalState P Q M) (e : Event P Q M) (i j : P) :
    (S.next e).chan i j =
      if (e.recvOn i j).isSome then (S.chan i j).tail
      else S.chan i j ++ (e.sentOn i j).toList := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | internal => simp [GlobalState.next, Event.recvOn, Event.sentOn]
  | send k m =>
    simp only [GlobalState.next, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all
  | recv k m =>
    simp only [GlobalState.next, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all

private theorem sent_concat (i j : P) (l : List (Event P Q M)) (e : Event P Q M) :
    sent i j (l ++ [e]) = sent i j l ++ (e.sentOn i j).toList := by
  simp only [sent, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e.sentOn i j <;> simp

private theorem received_concat (i j : P) (l : List (Event P Q M)) (e : Event P Q M) :
    received i j (l ++ [e]) = received i j l ++ (e.recvOn i j).toList := by
  simp only [received, List.filterMap_append, List.filterMap_cons, List.filterMap_nil]
  cases e.recvOn i j <;> simp

private theorem sentOn_eq_none_of_proc_ne {e : Event P Q M} {i j : P} (h : e.proc ≠ i) :
    e.sentOn i j = none := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | send k m =>
    simp only [Event.sentOn]
    rw [ite_eq_right_iff]
    rintro ⟨rfl, -⟩
    exact absurd rfl h
  | _ => rfl

private theorem recvOn_eq_none_of_proc_ne {e : Event P Q M} {i j : P} (h : e.proc ≠ j) :
    e.recvOn i j = none := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | recv k m =>
    simp only [Event.recvOn]
    rw [ite_eq_right_iff]
    rintro ⟨-, rfl⟩
    exact absurd rfl h
  | _ => rfl

private theorem sent_filter (i j : P) (l : List (Event P Q M)) :
    sent i j (l.filter (·.proc = i)) = sent i j l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.proc = i
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [sent, List.filterMap_cons] at ih ⊢
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [sent, List.filterMap_cons, sentOn_eq_none_of_proc_ne h] at ih ⊢
      exact ih

private theorem received_filter (i j : P) (l : List (Event P Q M)) :
    received i j (l.filter (·.proc = j)) = received i j l := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    by_cases h : e.proc = j
    · rw [List.filter_cons_of_pos (by simpa using h)]
      simp only [received, List.filterMap_cons] at ih ⊢
      rw [ih]
    · rw [List.filter_cons_of_neg (by simpa using h)]
      simp only [received, List.filterMap_cons, recvOn_eq_none_of_proc_ne h] at ih ⊢
      exact ih

-- The state of a process after a run is the state after its last event of the run.
private theorem run_state (S : GlobalState P Q M) (l : List (Event P Q M)) (p : P) :
    (run S l).state p = (l.filter (·.proc = p)).foldl (fun _ e => e.post) (S.state p) := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l e ih =>
    rw [run_concat, next_state, List.filter_append]
    by_cases h : e.proc = p
    · simp [h]
    · simp [h, ih]

-- The channel from `i` to `j` after a valid run holds the messages sent along it, minus those
-- received, and the received messages are an initial part of those sent.
private theorem run_chan {S : GlobalState P Q M} {l : List (Event P Q M)} (h : Valid sys S l)
    (i j : P) :
    received i j l <+: S.chan i j ++ sent i j l ∧
      (run S l).chan i j = (S.chan i j ++ sent i j l).drop (received i j l).length := by
  induction l using List.reverseRecOn with
  | nil => simp [received, sent, run]
  | append_singleton l e ih =>
    obtain ⟨hv, -, hocc⟩ := valid_concat.mp h
    obtain ⟨hpre, hch⟩ := ih hv
    have hle := hpre.length_le
    rw [run_concat, next_chan, sent_concat, received_concat, hch]
    rcases hr : e.recvOn i j with _ | m
    · simp only [Option.toList_none, List.append_nil, Option.isSome_none, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨hpre.trans ?_, ?_⟩
      · rw [← List.append_assoc]
        exact List.prefix_append _ _
      · rw [← List.append_assoc, List.drop_append_of_le_length (l₁ := S.chan i j ++ sent i j l) hle]
    · have hs : e.sentOn i j = none := by
        rcases e with ⟨p, s, s', a⟩
        cases a <;> simp_all [Event.recvOn, Event.sentOn]
      have hhead : ((S.chan i j ++ sent i j l).drop (received i j l).length).head? = some m := by
        rcases e with ⟨p, s, s', a⟩
        cases a with
        | recv k m' =>
          simp only [Event.recvOn] at hr
          split_ifs at hr with hk
          obtain ⟨rfl, rfl⟩ := hk
          cases hr
          rw [← hch]
          exact hocc.2 i m rfl
        | _ => simp [Event.recvOn] at hr
      simp only [hs, Option.toList_some, Option.toList_none, List.append_nil, Option.isSome_some,
        ↓reduceIte, List.length_append, List.length_singleton]
      refine ⟨?_, by rw [List.tail_drop]⟩
      obtain ⟨t, ht⟩ := hpre
      rw [List.head?_drop, ← ht, List.getElem?_append_right le_rfl, Nat.sub_self] at hhead
      cases t with
      | nil => simp at hhead
      | cons a t' =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hhead
        subst hhead
        exact ⟨t', by rw [← ht]; simp⟩

private theorem recvOn_of_act {e : Event P Q M} {i : P} {m : M} (h : e.act = .recv i m) :
    e.recvOn i e.proc = some m ∧ e.sentOn i e.proc = none := by
  rcases e with ⟨p, s, s', a⟩
  cases h
  simp [Event.recvOn, Event.sentOn]

private theorem prefix_getElem? {l₁ l₂ : List M} (h : l₁ <+: l₂) {n : ℕ} (hn : n < l₁.length) :
    l₁[n]? = l₂[n]? := by
  rw [List.getElem?_eq_getElem hn, List.getElem?_eq_getElem (lt_of_lt_of_le hn h.length_le),
    h.getElem hn]

-- In a valid run, an event of a process starts from the state that the earlier events of that
-- process lead to.
private theorem pre_eq_of_filter_eq {S : GlobalState P Q M} {l F₁ F₂ : List (Event P Q M)}
    {e : Event P Q M} (h : Valid sys S l) (hF : l.filter (·.proc = e.proc) = F₁ ++ e :: F₂) :
    e.pre = F₁.foldl (fun _ e => e.post) (S.state e.proc) := by
  obtain ⟨l₁, l₂, rfl, h₁, h₂⟩ := List.filter_eq_append_iff.mp hF
  obtain ⟨l₃, l₄, rfl, h₃, -, -⟩ := List.filter_eq_cons_iff.mp h₂
  rw [show l₁ ++ (l₃ ++ e :: l₄) = (l₁ ++ l₃) ++ e :: l₄ by simp] at h
  obtain ⟨-, hocc, -⟩ := (valid_append.mp h).2
  rw [← hocc.1, run_state, List.filter_append, h₁,
    List.filter_eq_nil_iff.mpr (fun x hx => h₃ x hx), List.append_nil]

-- A rearrangement of a valid run that keeps the order of the events of every process, and in
-- which no channel ever has more messages received than it had and was sent, is a valid run
-- with the same final state.
private theorem valid_of_filter_eq {S : GlobalState P Q M} {l l' : List (Event P Q M)}
    (hl : Valid sys S l) (hproc : ∀ p, l'.filter (·.proc = p) = l.filter (·.proc = p))
    (hcount : ∀ n i j, (received i j (l'.take n)).length ≤
      (S.chan i j).length + (sent i j (l'.take n)).length) :
    Valid sys S l' ∧ run S l' = run S l := by
  have hvalid : ∀ n, Valid sys S (l'.take n) := by
    intro n
    induction n with
    | zero => simp [Valid]
    | succ n ih =>
      rcases lt_or_ge n l'.length with hn | hn
      · have htake : l'.take (n + 1) = l'.take n ++ [l'[n]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hn, Option.toList_some]
        rw [htake]
        set e := l'[n] with he
        -- the projection of the prefix on `e`'s process ends with `e`
        have hpre : ∀ p, (l'.take n ++ [e]).filter (·.proc = p) <+: l.filter (·.proc = p) := by
          intro p
          rw [← htake, ← hproc]
          exact (List.take_prefix _ _).filter _
        have hmem : e ∈ l := by
          have : e ∈ l'.filter (·.proc = e.proc) :=
            List.mem_filter.mpr ⟨List.getElem_mem hn, by simp⟩
          rw [hproc] at this
          exact (List.mem_filter.mp this).1
        refine valid_concat.mpr ⟨ih, mem_events_of_valid hl e hmem, ?_, ?_⟩
        · obtain ⟨F₂, hF₂⟩ := hpre e.proc
          rw [List.filter_append, List.filter_singleton] at hF₂
          simp only [decide_true, Bool.cond_true, List.append_assoc, List.singleton_append] at hF₂
          rw [run_state, pre_eq_of_filter_eq hl hF₂.symm]
        · intro i m hact
          obtain ⟨hr, hs⟩ := recvOn_of_act hact
          obtain ⟨hpref, hch⟩ := run_chan ih i e.proc
          rw [hch, List.head?_drop]
          -- the message received is the next one received in `l` along that channel
          have h₁ : received i e.proc (l'.take n) ++ [m] <+: S.chan i e.proc ++ sent i e.proc l := by
            refine List.IsPrefix.trans ?_ (run_chan hl i e.proc).1
            have hc : received i e.proc (l'.take n ++ [e]) =
                received i e.proc (l'.take n) ++ [m] := by
              rw [received_concat, hr, Option.toList_some]
            rw [← hc, ← received_filter i e.proc l, ← received_filter i e.proc (l'.take n ++ [e])]
            exact (hpre e.proc).filterMap _
          have h₂ : S.chan i e.proc ++ sent i e.proc (l'.take n) <+:
              S.chan i e.proc ++ sent i e.proc l := by
            refine (List.prefix_append_right_inj _).mpr ?_
            rw [← sent_filter i e.proc l, ← hproc, ← sent_filter i e.proc (l'.take n)]
            exact ((List.take_prefix _ _).filter _).filterMap _
          have h₃ := hcount (n + 1) i e.proc
          rw [htake, received_concat, sent_concat, hr, hs] at h₃
          simp only [Option.toList_some, Option.toList_none, List.append_nil,
            List.length_append, List.length_singleton] at h₃
          rw [prefix_getElem? h₂ (by rw [List.length_append]; omega), ← prefix_getElem? h₁ (by simp)]
          simp
      · rwa [List.take_of_length_le (by omega : l'.length ≤ n + 1),
          ← List.take_of_length_le hn]
  have hv : Valid sys S l' := by simpa using hvalid l'.length
  refine ⟨hv, GlobalState.ext ?_ ?_⟩
  · funext p
    rw [run_state, run_state, hproc]
  · funext i j
    rw [(run_chan hv i j).2, (run_chan hl i j).2, ← sent_filter i j l', hproc, sent_filter,
      ← received_filter i j l', hproc, received_filter]

/-! ### Moving the events before each recording point ahead of those after it -/

-- The events of `l`, the first at position `n`, that occur before their process records its
-- state (at position `rec p` for process `p`), and those that occur at or after that point.
private def preEvents (rec : P → ℕ) : ℕ → List (Event P Q M) → List (Event P Q M)
  | _, [] => []
  | n, e :: l => if n < rec e.proc then e :: preEvents rec (n + 1) l else preEvents rec (n + 1) l

private def postEvents (rec : P → ℕ) : ℕ → List (Event P Q M) → List (Event P Q M)
  | _, [] => []
  | n, e :: l => if n < rec e.proc then postEvents rec (n + 1) l else e :: postEvents rec (n + 1) l

private theorem filter_take_cons_of_ne {e : Event P Q M} {p : P} (h : e.proc ≠ p)
    (l : List (Event P Q M)) (k : ℕ) :
    ((e :: l).take k).filter (·.proc = p) = (l.take (k - 1)).filter (·.proc = p) := by
  cases k with
  | zero => simp
  | succ k => simp [h]

private theorem filter_drop_cons_of_ne {e : Event P Q M} {p : P} (h : e.proc ≠ p)
    (l : List (Event P Q M)) (k : ℕ) :
    ((e :: l).drop k).filter (·.proc = p) = (l.drop (k - 1)).filter (·.proc = p) := by
  cases k with
  | zero => simp [h]
  | succ k => simp

private theorem filter_preEvents (rec : P → ℕ) (p : P) (n : ℕ) (l : List (Event P Q M)) :
    (preEvents rec n l).filter (·.proc = p) = (l.take (rec p - n)).filter (·.proc = p) := by
  induction l generalizing n with
  | nil => simp [preEvents]
  | cons e l ih =>
    by_cases hp : e.proc = p
    · subst hp
      by_cases hlt : n < rec e.proc
      · rw [show rec e.proc - n = rec e.proc - (n + 1) + 1 by omega]
        simp [preEvents, hlt, ih]
      · simp [preEvents, hlt, ih, show rec e.proc - n = 0 by omega,
          show rec e.proc - (n + 1) = 0 by omega]
    · rw [filter_take_cons_of_ne hp, show rec p - n - 1 = rec p - (n + 1) by omega, ← ih]
      simp only [preEvents]
      split_ifs
      · simp [hp]
      · rfl

private theorem filter_postEvents (rec : P → ℕ) (p : P) (n : ℕ) (l : List (Event P Q M)) :
    (postEvents rec n l).filter (·.proc = p) = (l.drop (rec p - n)).filter (·.proc = p) := by
  induction l generalizing n with
  | nil => simp [postEvents]
  | cons e l ih =>
    by_cases hp : e.proc = p
    · subst hp
      by_cases hlt : n < rec e.proc
      · rw [show rec e.proc - n = rec e.proc - (n + 1) + 1 by omega]
        simp [postEvents, hlt, ih]
      · simp [postEvents, hlt, ih, show rec e.proc - n = 0 by omega,
          show rec e.proc - (n + 1) = 0 by omega]
    · rw [filter_drop_cons_of_ne hp, show rec p - n - 1 = rec p - (n + 1) by omega, ← ih]
      simp only [postEvents]
      split_ifs
      · rfl
      · simp [hp]

omit [DecidableEq P] in
private theorem take_preEvents (rec : P → ℕ) (n : ℕ) (l : List (Event P Q M)) (k : ℕ) :
    ∃ t ≤ l.length, (preEvents rec n l).take k = preEvents rec n (l.take t) := by
  induction l generalizing n k with
  | nil => exact ⟨0, le_rfl, by simp [preEvents]⟩
  | cons e l ih =>
    by_cases hlt : n < rec e.proc
    · cases k with
      | zero => exact ⟨0, by simp, by simp [preEvents]⟩
      | succ k =>
        obtain ⟨t, ht, h⟩ := ih (n + 1) k
        exact ⟨t + 1, by simpa using ht, by simp [preEvents, hlt, h]⟩
    · obtain ⟨t, ht, h⟩ := ih (n + 1) k
      exact ⟨t + 1, by simpa using ht, by simp [preEvents, hlt, h]⟩

omit [DecidableEq P] in
private theorem take_postEvents (rec : P → ℕ) (n : ℕ) (l : List (Event P Q M)) (k : ℕ) :
    ∃ t ≤ l.length, (postEvents rec n l).take k = postEvents rec n (l.take t) := by
  induction l generalizing n k with
  | nil => exact ⟨0, le_rfl, by simp [postEvents]⟩
  | cons e l ih =>
    by_cases hlt : n < rec e.proc
    · obtain ⟨t, ht, h⟩ := ih (n + 1) k
      exact ⟨t + 1, by simpa using ht, by simp [postEvents, hlt, h]⟩
    · cases k with
      | zero => exact ⟨0, by simp, by simp [postEvents]⟩
      | succ k =>
        obtain ⟨t, ht, h⟩ := ih (n + 1) k
        exact ⟨t + 1, by simpa using ht, by simp [postEvents, hlt, h]⟩

omit [DecidableEq P] in
private theorem preEvents_append_postEvents_perm (rec : P → ℕ) (n : ℕ)
    (l : List (Event P Q M)) : (preEvents rec n l ++ postEvents rec n l).Perm l := by
  induction l generalizing n with
  | nil => simp [preEvents, postEvents]
  | cons e l ih =>
    by_cases hlt : n < rec e.proc
    · simpa [preEvents, postEvents, hlt] using (ih (n + 1)).cons e
    · simpa [preEvents, postEvents, hlt] using List.perm_middle.trans ((ih (n + 1)).cons e)

omit [DecidableEq P] in
private theorem preEvents_eq_of_le (rec : P → ℕ) (l : List (Event P Q M)) {n k : ℕ}
    (h : ∀ p, n + k ≤ rec p) :
    preEvents rec n l = l.take k ++ preEvents rec (n + k) (l.drop k) ∧
      postEvents rec n l = postEvents rec (n + k) (l.drop k) := by
  induction l generalizing n k with
  | nil => simp [preEvents, postEvents]
  | cons e l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hlt : n < rec e.proc := by have := h e.proc; omega
      obtain ⟨h₁, h₂⟩ := ih (n := n + 1) (k := k) (fun p => by have := h p; omega)
      rw [show n + (k + 1) = n + 1 + k by omega]
      exact ⟨by simp [preEvents, hlt, h₁], by simp [postEvents, hlt, h₂]⟩

-- **Theorem 1 of Chandy and Lamport, for recording points.** Let process `p` record its state
-- at position `rec p` of a computation `seq`, and let the marker on the channel from `i` to `j`
-- be received at position `mk i j`, so that `j` records no later, and so that exactly the
-- messages sent along that channel before `i` records are received before the marker. If every
-- recording point lies between `ι` and `φ`, then moving the events before their process's
-- recording point ahead of the others gives a computation that agrees with `seq` outside the
-- positions `ι, …, φ - 1`, has the same global states up to `ι` and from `φ` on, and passes
-- through the recorded global state.
private theorem exists_reordering {seq : List (Event P Q M)} (hseq : Valid sys sys.initial seq)
    (rec : P → ℕ) (mk : P → P → ℕ) {ι φ : ℕ} (hιφ : ι ≤ φ) (hφ : φ ≤ seq.length)
    (hι : ∀ p, ι ≤ rec p) (hrec : ∀ p, rec p ≤ φ) (hmk : ∀ i j, rec j ≤ mk i j)
    (hfifo : ∀ i j,
      (received i j (seq.take (mk i j))).length = (sent i j (seq.take (rec i))).length) :
    ∃ seq', Valid sys sys.initial seq' ∧ seq'.length = seq.length ∧
      seq'.take ι = seq.take ι ∧ seq'.drop φ = seq.drop φ ∧
      ((seq'.take φ).drop ι).Perm ((seq.take φ).drop ι) ∧
      (∀ n, n ≤ ι ∨ φ ≤ n → run sys.initial (seq'.take n) = run sys.initial (seq.take n)) ∧
      ∃ k, ι ≤ k ∧ k ≤ φ ∧ run sys.initial (seq'.take k) =
        ⟨fun p => (run sys.initial (seq.take (rec p))).state p,
          fun i j => (received i j (seq.take (mk i j))).drop
            (received i j (seq.take (rec j))).length⟩ := by
  set A := seq.take φ with hA
  set D := seq.drop φ with hD
  set pre := preEvents rec 0 A with hpre
  set post := postEvents rec 0 A with hpost
  clear_value pre post A D
  have hAlen : A.length = φ := by simp [hA, hφ]
  have hseqA : A ++ D = seq := by rw [hA, hD, List.take_append_drop]
  have hperm : (pre ++ post).Perm A := by
    rw [hpre, hpost]
    exact preEvents_append_postEvents_perm rec 0 A
  have hlen : (pre ++ post).length = φ := by rw [hperm.length_eq, hAlen]
  have htakeA : ∀ x, x ≤ φ → A.take x = seq.take x := fun x hx => by
    rw [hA, List.take_take, Nat.min_eq_left hx]
  obtain ⟨hpre_split, hpost_split⟩ := preEvents_eq_of_le rec A (n := 0) (k := ι)
    (fun p => by simpa using hι p)
  simp only [Nat.zero_add, ← hpre, ← hpost] at hpre_split hpost_split
  have hAι : (A.take ι).length = ι := by simp [hAlen, hιφ]
  -- the projections of the rearranged events on each process are those of `A`
  have hprojA : ∀ p, (pre ++ post).filter (·.proc = p) = A.filter (·.proc = p) := by
    intro p
    rw [List.filter_append, hpre, hpost, filter_preEvents, filter_postEvents, Nat.sub_zero,
      ← List.filter_append, List.take_append_drop]
  have hproc : ∀ p, (pre ++ post ++ D).filter (·.proc = p) = seq.filter (·.proc = p) := by
    intro p
    rw [List.filter_append, hprojA, ← List.filter_append, hseqA]
  -- valid prefixes of `seq` receive no more than they send along each channel
  have hvtake : ∀ x, Valid sys sys.initial (seq.take x) := fun x =>
    (valid_append.mp (by rwa [List.take_append_drop])).1
  have hrecv_pre : ∀ x i j, received i j (seq.take x) <+: sent i j (seq.take x) := fun x i j => by
    simpa [System.initial] using (run_chan (hvtake x) i j).1
  have hmono_r : ∀ x y i j, x ≤ y →
      (received i j (seq.take x)).length ≤ (received i j (seq.take y)).length := fun x y i j h =>
    (((List.take_prefix_take_left (l := seq) h)).filterMap _).length_le
  have hmono_s : ∀ x y i j, x ≤ y →
      (sent i j (seq.take x)).length ≤ (sent i j (seq.take y)).length := fun x y i j h =>
    (((List.take_prefix_take_left (l := seq) h)).filterMap _).length_le
  have hineq : ∀ i j a b, (a ≤ b ∨ (a ≤ rec j ∧ rec i ≤ b)) →
      (received i j (seq.take a)).length ≤ (sent i j (seq.take b)).length := by
    rintro i j a b (h | ⟨h₁, h₂⟩)
    · exact (hrecv_pre a i j).length_le.trans (hmono_s a b i j h)
    · calc (received i j (seq.take a)).length
          ≤ (received i j (seq.take (mk i j))).length := hmono_r _ _ _ _ (h₁.trans (hmk i j))
        _ = (sent i j (seq.take (rec i))).length := hfifo i j
        _ ≤ (sent i j (seq.take b)).length := hmono_s _ _ _ _ h₂
  -- every prefix of the rearrangement projects on each process like a prefix of `seq`
  have hcut : ∀ n, ∃ g : P → ℕ, (∀ p, ((pre ++ post ++ D).take n).filter (·.proc = p) =
      (seq.take (g p)).filter (·.proc = p)) ∧ ∀ i j, g j ≤ g i ∨ (g j ≤ rec j ∧ rec i ≤ g i) := by
    intro n
    rcases le_or_gt n pre.length with hn | hn
    · obtain ⟨t, ht, htk⟩ := take_preEvents rec 0 A n
      rw [← hpre] at htk
      refine ⟨fun p => min (rec p) t, fun p => ?_, fun i j => ?_⟩
      · rw [List.append_assoc, List.take_append, Nat.sub_eq_zero_of_le hn, List.take_zero,
          List.append_nil, htk, filter_preEvents, Nat.sub_zero, List.take_take,
          ← htakeA _ ((Nat.min_le_right _ _).trans (ht.trans hAlen.le))]
      · dsimp only
        simp only [Nat.min_def]
        split_ifs <;> omega
    · have hpre_take : (pre ++ post ++ D).take n =
          pre ++ (post ++ D).take (n - pre.length) := by
        rw [List.append_assoc, List.take_append, List.take_of_length_le hn.le]
      rcases le_or_gt (n - pre.length) post.length with hn' | hn'
      · obtain ⟨t, ht, htk⟩ := take_postEvents rec 0 A (n - pre.length)
        rw [← hpost] at htk
        have htA : t ≤ φ := ht.trans hAlen.le
        refine ⟨fun p => max (rec p) t, fun p => ?_, fun i j => ?_⟩
        · dsimp only
          rw [hpre_take, List.take_append, Nat.sub_eq_zero_of_le hn', List.take_zero,
            List.append_nil, htk, List.filter_append, hpre, filter_preEvents, filter_postEvents,
            Nat.sub_zero]
          rcases le_or_gt (rec p) t with hpt | hpt
          · have e₁ : A.take (rec p) = (A.take t).take (rec p) := by
              rw [List.take_take, Nat.min_eq_left hpt]
            rw [Nat.max_eq_right hpt, e₁, ← List.filter_append, List.take_append_drop,
              htakeA _ htA]
          · rw [Nat.max_eq_left hpt.le, List.drop_eq_nil_of_le (by simp; omega),
              List.filter_nil, List.append_nil, htakeA _ (hrec p)]
        · dsimp only
          simp only [Nat.max_def]
          split_ifs <;> omega
      · refine ⟨fun _ => φ + (n - pre.length - post.length), fun p => ?_, fun i j => Or.inl le_rfl⟩
        rw [hpre_take, List.take_append, List.take_of_length_le hn'.le, ← List.append_assoc,
          List.filter_append, hprojA, ← List.filter_append, hD, hA, ← List.take_add]
  have hcount : ∀ n i j, (received i j ((pre ++ post ++ D).take n)).length ≤
      (sys.initial.chan i j).length + (sent i j ((pre ++ post ++ D).take n)).length := by
    intro n i j
    obtain ⟨g, hg, hgc⟩ := hcut n
    rw [show sys.initial.chan i j = [] from rfl, List.length_nil, Nat.zero_add,
      ← received_filter i j, hg j, received_filter, ← sent_filter i j, hg i, sent_filter]
    exact hineq i j (g j) (g i) (hgc i j)
  obtain ⟨hv', -⟩ := valid_of_filter_eq hseq hproc hcount
  -- the rearranged events up to `φ` lead to the same global state as `A`
  have hrunA : run sys.initial (pre ++ post) = run sys.initial A := by
    have hvA : Valid sys sys.initial A := by
      rw [hA]
      exact hvtake φ
    refine (valid_of_filter_eq hvA hprojA (fun n i j => ?_)).2
    have h₁ : (pre ++ post ++ D).take (min n φ) = (pre ++ post).take n := by
      rw [List.take_append, Nat.sub_eq_zero_of_le (by rw [hlen]; exact Nat.min_le_right _ _),
        List.take_zero, List.append_nil, ← hlen, ← List.take_take, List.take_length]
    have := hcount (min n φ) i j
    rwa [h₁] at this
  have hseq'take : ∀ x, φ ≤ x → (pre ++ post ++ D).take x = (pre ++ post) ++ D.take (x - φ) :=
    fun x hx => by rw [List.take_append, List.take_of_length_le (by omega), hlen]
  have hseqtake : ∀ x, φ ≤ x → seq.take x = A ++ D.take (x - φ) := fun x hx => by
    rw [← hseqA, List.take_append, List.take_of_length_le (by omega), hAlen]
  have htakeι : (pre ++ post ++ D).take ι = seq.take ι := by
    rw [List.append_assoc, hpre_split, List.append_assoc, List.take_left' hAι, htakeA ι hιφ]
  refine ⟨pre ++ post ++ D, hv', ?_, htakeι, ?_, ?_, ?_, pre.length, ?_, ?_, ?_⟩
  · rw [List.length_append, hlen, ← hAlen, ← List.length_append, hseqA]
  · rw [List.drop_left' hlen]
  · rw [List.take_left' hlen, hpre_split, List.append_assoc, List.drop_left' hAι, hpost_split]
    exact preEvents_append_postEvents_perm rec ι (A.drop ι)
  · rintro n (hn | hn)
    · have h₁ : (pre ++ post ++ D).take n = ((pre ++ post ++ D).take ι).take n := by
        rw [List.take_take, Nat.min_eq_left hn]
      have h₂ : seq.take n = (seq.take ι).take n := by
        rw [List.take_take, Nat.min_eq_left hn]
      rw [h₁, h₂, htakeι]
    · rw [hseq'take n hn, hseqtake n hn, run_append _ (pre ++ post), run_append _ A, hrunA]
  · rw [hpre_split, List.length_append, hAι]
    exact Nat.le_add_right _ _
  · rw [← hlen, List.length_append]
    exact Nat.le_add_right _ _
  · rw [List.append_assoc, List.take_left]
    have hvpre : Valid sys sys.initial pre := (valid_append.mp (by rwa [List.append_assoc] at hv')).1
    refine GlobalState.ext ?_ ?_
    · funext p
      rw [run_state, hpre, filter_preEvents, Nat.sub_zero, htakeA _ (hrec p), ← run_state]
    · funext i j
      rw [(run_chan hvpre i j).2, ← sent_filter i j, hpre, filter_preEvents, Nat.sub_zero,
        htakeA _ (hrec i), sent_filter, ← hpre, ← received_filter i j, hpre, filter_preEvents,
        Nat.sub_zero, htakeA _ (hrec j), received_filter]
      congr 1
      have h₁ : received i j (seq.take (mk i j)) <+: sent i j seq :=
        (hrecv_pre _ i j).trans ((List.take_prefix _ _).filterMap _)
      have h₂ : sent i j (seq.take (rec i)) <+: sent i j seq := (List.take_prefix _ _).filterMap _
      simpa [System.initial] using
        ((List.prefix_of_prefix_length_le h₂ h₁ (hfifo i j).ge).eq_of_length (hfifo i j).symm)

private theorem act_of_sentOn {e : Event P Q M} {i j : P} {m : M} (h : e.sentOn i j = some m) :
    e.act = .send j m ∧ e.proc = i := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | send k m' =>
    simp only [Event.sentOn] at h
    split_ifs at h with hk
    obtain ⟨rfl, rfl⟩ := hk
    cases h
    exact ⟨rfl, rfl⟩
  | _ => simp [Event.sentOn] at h

-- No message is ever sent along a pair of processes that is not a channel of the network.
private theorem sent_eq_nil_of_not_adj {S : GlobalState P Q M} {l : List (Event P Q M)}
    (h : Valid sys S l) {i j : P} (hij : ¬ sys.net.Adj i j) : sent i j l = [] := by
  refine List.filterMap_eq_nil_iff.mpr fun e he => ?_
  rcases hs : e.sentOn i j with _ | m
  · rfl
  · obtain ⟨hact, rfl⟩ := act_of_sentOn hs
    exact absurd (sys.adj_of_send e (mem_events_of_valid h e he) j m hact) hij

private theorem valid_take {S : GlobalState P Q M} {l : List (Event P Q M)} (h : Valid sys S l)
    (n : ℕ) : Valid sys S (l.take n) :=
  (valid_append.mp (by rwa [List.take_append_drop])).1

private theorem mtr_of_valid {S : GlobalState P Q M} {l : List (Event P Q M)}
    (h : Valid sys S l) : sys.lts.MTr S l (run S l) := by
  induction l generalizing S with
  | nil => exact LTS.MTr.refl
  | cons e l ih => exact LTS.MTr.stepL ⟨h.1, h.2.1, rfl⟩ (ih h.2.2)

private theorem mtr_take {S : GlobalState P Q M} {l : List (Event P Q M)} (h : Valid sys S l)
    {a b : ℕ} (hab : a ≤ b) :
    sys.lts.MTr (run S (l.take a)) ((l.drop a).take (b - a)) (run S (l.take b)) := by
  have hl : l.take b = l.take a ++ (l.drop a).take (b - a) := by
    rw [← List.take_add, Nat.add_sub_cancel' hab]
  have hv := valid_take h b
  rw [hl] at hv ⊢
  rw [run_append]
  exact mtr_of_valid (valid_append.mp hv).2

private theorem preserves_of_mtr {y : GlobalState P Q M → Prop}
    (hy : ∀ X e X', sys.lts.Tr X e X' → y X → y X') {X Y : GlobalState P Q M}
    {μs : List (Event P Q M)} (h : sys.lts.MTr X μs Y) (hX : y X) : y Y := by
  induction h with
  | refl => exact hX
  | stepL htr _ ih => exact ih (hy _ _ _ htr hX)

end Runs


/-! ### The Chandy–Lamport snapshot algorithm -/

/-- **States of a FIFO system running the Chandy–Lamport algorithm.** Such a state gives the
state of every process; for every ordered pair of processes $i, j$, the items in transit along the
channel from $i$ to $j$, oldest first, each a message or a marker; the state that each process has
recorded, if it has recorded one; for every ordered pair of processes $i, j$, the messages that
$j$ has recorded for the channel from $i$ to $j$; and whether $j$ has received the marker sent
along that channel. -/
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
$i$. -/
inductive SnapshotStep (P Q M : Type*) where
  /-- An event of the system. -/
  | event (e : Event P Q M) : SnapshotStep P Q M
  /-- Process `p` records its state spontaneously. -/
  | record (p : P) : SnapshotStep P Q M
  /-- Process `j` receives the marker at the head of the channel from `i`. -/
  | marker (i j : P) : SnapshotStep P Q M

/-- **The event of a step of the Chandy–Lamport algorithm.** A step that is an event $e$ of the
system has the event $e$; a recording step and the receipt of a marker have none. -/
def SnapshotStep.event? : SnapshotStep P Q M → Option (Event P Q M)
  | .event e => some e
  | _ => none

/-- **Termination of the Chandy–Lamport algorithm.** The algorithm has terminated in a state $A$
on a network $G$ when every process has recorded its state and, for every edge $i \to j$ of $G$,
process $j$ has received the marker from $i$. -/
def SnapshotState.Terminated (A : SnapshotState P Q M) (net : Digraph P) : Prop :=
  (∀ p, (A.recorded p).isSome) ∧ ∀ i j, net.Adj i j → A.markerReceived i j = true

/-- **The recorded global state of the Chandy–Lamport algorithm.** The global state recorded in a
state $A$ of the algorithm gives each process the state it has recorded (its current state if it
has recorded none), and the channel from each process $i$ to each process $j$ the messages that
$j$ has recorded for it. -/
def SnapshotState.recordedState (A : SnapshotState P Q M) : GlobalState P Q M :=
  ⟨fun p => (A.recorded p).getD (A.state p), A.chanRecord⟩

/-- **The initial state of the Chandy–Lamport algorithm.** Every process is in its initial state,
every channel is empty, and no process has recorded its state, recorded a message or received a
marker. -/
def System.snapshotInitial (sys : System P Q M) : SnapshotState P Q M :=
  ⟨sys.init, fun _ _ => [], fun _ => none, fun _ _ => [], fun _ _ => false⟩

variable [DecidableEq P]

/-- **A process records its state in the Chandy–Lamport algorithm.** In the state
$A.\mathrm{recordAt}(G, p)$, process $p$ has recorded its current state and has added a marker at
the tail of the channel from $p$ to every process $j$ with an edge $p \to j$ of the network $G$;
everything else is as in $A$. -/
def SnapshotState.recordAt (A : SnapshotState P Q M) (net : Digraph P) [DecidableRel net.Adj]
    (p : P) : SnapshotState P Q M :=
  { A with
    recorded := Function.update A.recorded p (some (A.state p))
    chan := fun i j => if i = p ∧ net.Adj p j then A.chan i j ++ [none] else A.chan i j }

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
  and $j$ notes that it has received the marker from $i$. -/
def System.snapshotLTS (sys : System P Q M) [DecidableRel sys.net.Adj] :
    LTS (SnapshotState P Q M) (SnapshotStep P Q M) where
  Tr A s A' :=
    match s with
    | .event e =>
      e ∈ sys.events ∧ A.state e.proc = e.pre ∧
        (∀ i m, e.act = .recv i m → (A.chan i e.proc).head? = some (some m)) ∧
        A' = { A with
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
    | .record p => A.recorded p = none ∧ A' = A.recordAt sys.net p
    | .marker i j =>
      (A.chan i j).head? = some none ∧
        A' = (fun B : SnapshotState P Q M =>
          { B with
            chan := fun a b => if a = i ∧ b = j then (B.chan a b).tail else B.chan a b
            markerReceived := fun a b => if a = i ∧ b = j then true else B.markerReceived a b })
          (if (A.recorded j).isSome then A else A.recordAt sys.net j)


/-! ### Runs of the algorithm -/

section SnapshotRuns

variable {sys : System P Q M} [DecidableRel sys.net.Adj]

-- The state after an event in a run of the algorithm.
private def applyEvent (A : SnapshotState P Q M) (e : Event P Q M) : SnapshotState P Q M :=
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

-- The state after the marker at the head of the channel from `i` to `j` is received.
private def removeMarker (B : SnapshotState P Q M) (i j : P) : SnapshotState P Q M :=
  { B with
    chan := fun a b => if a = i ∧ b = j then (B.chan a b).tail else B.chan a b
    markerReceived := fun a b => if a = i ∧ b = j then true else B.markerReceived a b }

private theorem applyEvent_chan (A : SnapshotState P Q M) (e : Event P Q M) (i j : P) :
    (applyEvent A e).chan i j =
      if (e.recvOn i j).isSome then (A.chan i j).tail
      else A.chan i j ++ ((e.sentOn i j).map some).toList := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | internal => simp [applyEvent, Event.recvOn, Event.sentOn]
  | send k m =>
    simp only [applyEvent, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all
  | recv k m =>
    simp only [applyEvent, Event.recvOn, Event.sentOn]
    split_ifs <;> simp_all

private theorem applyEvent_chanRecord (A : SnapshotState P Q M) (e : Event P Q M) (i j : P) :
    (applyEvent A e).chanRecord i j =
      if (A.recorded j).isSome ∧ A.markerReceived i j = false then
        A.chanRecord i j ++ (e.recvOn i j).toList
      else A.chanRecord i j := by
  rcases e with ⟨p, s, s', a⟩
  cases a with
  | recv k m =>
    simp only [applyEvent, Event.recvOn]
    split_ifs <;> simp_all
  | _ => simp [applyEvent, Event.recvOn]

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
    Inv sys ι φ (applyEvent A e) (u ++ [e]) rec := by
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
      · push_neg at hc
        obtain ⟨hadj, hrec, hmr⟩ := hc
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hrec
        obtain ⟨L₁, L₂, hL, hL', -⟩ := h.marked i e.proc a hadj ha (by simpa using hmr)
        exact hchan i e.proc _ (Or.inr ⟨L₁, L₂, hL, hL'⟩) rfl m hm
  · funext p
    rw [run_concat, next_state, ← h.state]
    simp only [applyEvent, Function.update_apply, eq_comm (a := p)]
  · intro p a ha
    obtain ⟨h₁, h₂, h₃, h₄⟩ := h.rec_some p a ha
    exact ⟨by simp; omega, h₂, h₃, by rw [htake a h₁]; exact h₄⟩
  · intro i j hc
    rw [applyEvent_chan, h.plain i j hc, sent_concat, received_concat]
    rcases hr : e.recvOn i j with _ | m
    · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Option.toList_none,
        List.append_nil, ← List.map_append]
      rw [List.drop_append_of_le_length (hle i j)]
      cases e.sentOn i j <;> simp
    · simp [sentOn_eq_none_of_recvOn hr, ← List.map_tail, List.tail_drop]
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
        | cons x L₁ => simp at hh; exact ⟨L₁, by rw [hh]⟩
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
    · have hcr : (applyEvent A e).chanRecord i j = A.chanRecord i j := by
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

private theorem inv_removeMarker {A : SnapshotState P Q M} {u : List (Event P Q M)}
    {rec : P → Option ℕ} (h : Inv sys ι φ A u rec) {i j : P}
    (hhead : (A.chan i j).head? = some none) (hj : (A.recorded j).isSome) :
    Inv sys ι φ (removeMarker A i j) u rec := by
  -- the channel from `i` to `j` carries a marker at its head
  have hm : ¬ (¬ sys.net.Adj i j ∨ rec i = none ∨ A.markerReceived i j = true) := by
    intro hc
    rw [h.plain i j hc, List.head?_map] at hhead
    simp at hhead
  push_neg at hm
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
    simp only [removeMarker]
    split_ifs with hxy
    · obtain ⟨rfl, rfl⟩ := hxy
      rw [hL, ← hL']
      simp
    · refine h.plain x y ?_
      simpa [removeMarker, hxy] using hc
  · intro x y b hadj' hb hmr'
    have hxy : ¬ (x = i ∧ y = j) := fun hxy => by simp [removeMarker, hxy] at hmr'
    have hmr'' : A.markerReceived x y = false := by
      simp only [removeMarker] at hmr'
      rwa [ite_eq_right hxy] at hmr'
    simp only [removeMarker, ite_eq_right hxy]
    exact h.marked x y b hadj' hb hmr''
  · intro x y hmr'
    by_cases hxy : x = i ∧ y = j
    · obtain ⟨rfl, rfl⟩ := hxy
      refine ⟨hadj, u.length, a, a', le_rfl, ha, ha', (h.rec_some y a' ha').1, ?_, ?_⟩
      · rw [List.take_length]
        simpa using hcnt
      · have := h.collecting x y (by simpa using hmr)
        simp only [ha'] at this
        simp [removeMarker, this]
    · have hmr'' : A.markerReceived x y = true := by
        simp only [removeMarker] at hmr'
        rwa [ite_eq_right hxy] at hmr'
      simpa [removeMarker, hxy] using h.done x y hmr''
  · intro x y hmr'
    have hxy : ¬ (x = i ∧ y = j) := fun hxy => by simp [removeMarker, hxy] at hmr'
    have hmr'' : A.markerReceived x y = false := by
      simp only [removeMarker] at hmr'
      rwa [ite_eq_right hxy] at hmr'
    simpa [removeMarker] using h.collecting x y hmr''

private theorem filterMap_event?_cons (μ : SnapshotStep P Q M)
    (σ : List (SnapshotStep P Q M)) :
    (μ :: σ).filterMap SnapshotStep.event? =
      μ.event?.toList ++ σ.filterMap SnapshotStep.event? := by
  cases μ <;> rfl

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
      have hstep : ∃ rec₁, Inv sys ι φ (removeMarker (if (A₀.recorded j).isSome then A₀ else
          A₀.recordAt sys.net j) i j) u rec₁ := by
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
      have h₂ : Inv sys ι φ (removeMarker (if (A₀.recorded j).isSome then A₀ else
          A₀.recordAt sys.net j) i j)
          (u ++ (SnapshotStep.marker (Q := Q) (M := M) i j).event?.toList) rec₁ := by
        simpa [SnapshotStep.event?] using h₁
      exact ih h₂ hshift

end SnapshotRuns


/-- **Correctness of the Chandy–Lamport snapshot algorithm.** Consider a FIFO system, as above,
whose processes $P$ are connected by the channels $i \to j$ of a network $G$, and a run of the
system with the Chandy–Lamport algorithm superimposed on it, from its initial state through a
finite sequence $\sigma$ of steps to a state $A$ in which the algorithm has terminated: every
process has recorded its state and, for every channel $i \to j$ of $G$, process $j$ has received
the marker from $i$. Let $\mathit{seq} = (e_0, \dots, e_{n-1})$ be the events of the system among
these steps, in order, and let $\iota \le \varphi \le n$ be such that each recording step and each
receipt of a marker comes after at least $\iota$ and at most $\varphi$ of these events, so that the
algorithm runs between the global states $S_\iota$ and $S_\varphi$. Then $\mathit{seq}$ is a
computation of the system, with global states $S_0, \dots, S_n$, and there is a computation
$\mathit{seq}' = (e'_0, \dots, e'_{n-1})$, with global states $S'_0, \dots, S'_n$ and $S'_n = S_n$,
such that

* $e'_i = e_i$ for $i < \iota$ and for $i \ge \varphi$, and $e'_\iota, \dots, e'_{\varphi - 1}$ is a
  permutation of $e_\iota, \dots, e_{\varphi - 1}$;
* $S'_i = S_i$ for $i \le \iota$ and for $i \ge \varphi$;
* $S'_k = S^*$ for some $k$ with $\iota \le k \le \varphi$, where $S^*$ is the recorded global
  state: each process in the state it recorded, and each channel $i \to j$ holding the messages
  that $j$ received from $i$ after recording its state and before receiving the marker from $i$.

Moreover, $S^*$ is reachable from $S_\iota$, and $S_\varphi$ from $S^*$, by events of the system;
and every predicate on global states that is preserved by each event of the system, if it holds in
$S^*$, holds in $S_\varphi$, and if it holds in $S_\iota$, holds in $S^*$.

Source: [K. M. Chandy and L. Lamport, *Distributed snapshots: determining global states of
distributed systems* (§3.2, §4 Theorem 1, §5)][chandylamport1985], whose network is strongly
connected, so that the algorithm, once initiated, terminates. -/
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
