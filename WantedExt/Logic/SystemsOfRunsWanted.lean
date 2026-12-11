/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.List.Basic

@[expose] public section

namespace MathlibExt.Logic.SystemsOfRunsWanted

open scoped NNReal

inductive MessageAction (n : ℕ) (Message : Type) where
  | send (receiver : Fin n) (message : Message)
  | receive (sender : Fin n) (message : Message)

structure TimedEvent (n : ℕ) (Message : Type) where
  time : ℝ≥0
  action : MessageAction n Message

structure LocalHistory (n : ℕ) (State Message : Type) where
  initialState : State
  messages : List (MessageAction n Message × Option ℝ)
  clockRange : Option (Set ℝ)

structure RunData (n : ℕ) (State Message : Type) where
  wakeUp : Fin n → ℝ≥0
  initialState : Fin n → State
  clockReading : Fin n → ℝ≥0 → Option ℝ
  events : Fin n → ℕ → Option (TimedEvent n Message)
  history : Fin n → ℝ≥0 → Option (LocalHistory n State Message)

def AlongLink (n : ℕ) (Message : Type) (network : Fin n → Fin n → Prop)
    (p : Fin n) (action : MessageAction n Message) : Prop :=
  match action with
  | .send q _ => network p q
  | .receive q _ => network q p

def clockRangeThrough (n : ℕ) (State Message : Type) (r : RunData n State Message)
    (p : Fin n) (t : ℝ≥0) : Set ℝ :=
  {c | ∃ s : ℝ≥0, r.wakeUp p ≤ s ∧ s ≤ t ∧ r.clockReading p s = some c}

structure IsRun (n : ℕ) (State Message : Type) (network : Fin n → Fin n → Prop)
    (hasClock : Fin n → Bool) (r : RunData n State Message) : Prop where
  clock_defined : ∀ (p : Fin n) (t : ℝ≥0),
    (∃ c : ℝ, r.clockReading p t = some c) ↔ hasClock p = true ∧ r.wakeUp p ≤ t
  clock_monotone : ∀ (p : Fin n) (s t : ℝ≥0) (a b : ℝ),
    r.wakeUp p ≤ s → s ≤ t →
      r.clockReading p s = some a → r.clockReading p t = some b → a ≤ b
  event_awake : ∀ (p : Fin n) (k : ℕ) (e : TimedEvent n Message),
    r.events p k = some e → r.wakeUp p ≤ e.time
  event_link : ∀ (p : Fin n) (k : ℕ) (e : TimedEvent n Message),
    r.events p k = some e → AlongLink n Message network p e.action
  event_initial_segment : ∀ (p : Fin n) (i j : ℕ) (e : TimedEvent n Message),
    i < j → r.events p j = some e → (r.events p i).isSome = true
  event_order : ∀ (p : Fin n) (i j : ℕ) (e f : TimedEvent n Message),
    i < j → r.events p i = some e → r.events p j = some f → e.time ≤ f.time
  history_before : ∀ (p : Fin n) (t : ℝ≥0),
    t < r.wakeUp p → r.history p t = none
  history_after : ∀ (p : Fin n) (t : ℝ≥0), r.wakeUp p ≤ t →
    ∃ past : List (TimedEvent n Message),
      (∀ k : Fin past.length, r.events p k.val = some (past.get k)) ∧
      (∀ (k : ℕ) (e : TimedEvent n Message),
        r.events p k = some e → (e.time < t ↔ k < past.length)) ∧
      r.history p t = some {
        initialState := r.initialState p
        messages := past.map (fun e => (e.action, r.clockReading p e.time))
        clockRange := if hasClock p = true then some (clockRangeThrough n State Message r p t)
          else none }

structure SystemData (State Message : Type) where
  processorCount : ℕ
  network : Fin processorCount → Fin processorCount → Prop
  hasClock : Fin processorCount → Bool
  runs : Set (RunData processorCount State Message)
  points : Set (RunData processorCount State Message × ℝ≥0)

/-- **Systems of runs.** `SystemOfRuns State Message` specifies the type
`{s : SystemData State Message // 2 ≤ s.processorCount ∧
  (∀ r ∈ s.runs, IsRun s.processorCount State Message s.network s.hasClock r) ∧
  (∀ r t, (r, t) ∈ s.points ↔ r ∈ s.runs)}`,
by requiring the recorded type to equal this subtype. Thus its elements range over all
systems satisfying these conditions, with an arbitrary, possibly empty set `R` of runs.

A system has finitely many processors, a communication-link relation and clock availability
for each processor. External real time is restricted to `[0, ∞)`; processors are state
machines represented here by their initial states and local histories. Each run assigns
nonnegative wake-up times, initial states and histories at every nonnegative real time,
representing execution from time zero forever. Clock readings exist exactly when the
processor has a clock and has woken up, and are real-valued and nondecreasing thereafter.
Send and receive events occur at or after wake-up along network links, with occupied indices
forming an initial segment of the natural numbers, in nondecreasing time order; indices
retain the order of simultaneous events. Before wake-up the history is empty. At and after
wake-up it contains the initial state and exactly the finite prefix of message events
strictly before the observation time, with clock readings at event times when clocked.
Clocked histories also contain exactly the set of readings from wake-up through the
observation time, inclusive; unclocked histories have neither clock labels nor a clock range.
Event logs may be infinite, but each message prefix is finite. A pair `(r, t)`, with `t ≥ 0`,
is a point of the system exactly when `r ∈ R`.

Source: J. Y. Halpern and Y. Moses, "Knowledge and common knowledge in a distributed
environment", Journal of the ACM 37(3):549–587, 1990, Section 5, pp. 10–11 of
https://arxiv.org/abs/cs/0006009v1; https://doi.org/10.1145/79147.79161. -/
def_wanted SystemOfRuns (State Message : Type) :
    {T : Type // T =
      {s : SystemData State Message //
        2 ≤ s.processorCount ∧
        (∀ r ∈ s.runs, IsRun s.processorCount State Message s.network s.hasClock r) ∧
        (∀ (r : RunData s.processorCount State Message) (t : ℝ≥0),
          (r, t) ∈ s.points ↔ r ∈ s.runs)}}

end MathlibExt.Logic.SystemsOfRunsWanted
