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

end Runs

end Cslib.Distributed.ChandyLamport
