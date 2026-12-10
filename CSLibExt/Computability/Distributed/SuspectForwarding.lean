/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import CSLibExt.Computability.Distributed.FailureDetector
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

/-!
# Suspect forwarding: from weak to strong completeness

Chandra and Toueg's reduction algorithm turns a failure detector with weak completeness into one
with strong completeness and keeps its accuracy. Every process repeatedly sends the set of
processes that its local failure detector module suspects to every process; when it receives the
set `S` from a process `q`, it replaces its output by `(output ∪ S) \ {q}`. The outputs form the
history of the emulated failure detector.

## Main definitions

* `forwarding s`: the protocol whose computation events send the set `s` to every process and
  whose deliveries make this update.
* `IsRun F H C e`: the configurations `C` and the events `e` form a run of the algorithm for the
  failure pattern `F` and the failure detector history `H`.
* `emulated D`: the failure detector whose histories for a pattern `F` are the output histories of
  the runs for `F` and the histories of `D` for `F`.

## Main statements

* `suspect_forwarding`: weak completeness becomes strong completeness, the four accuracy
  properties are kept, and the emulated detector of a detector of `Q`, `W`, `◇Q` or `◇W` is in
  `P`, `S`, `◇P` or `◇S`.
* `detectors_subset_and_emulated_mem`: the four pairs of classes are equivalent in the sense of
  Chandra and Toueg's Corollary 3.5.
* `exists_isRun`: every failure pattern and history admit a run.

## Implementation notes

The configurations, events and transitions are those of the asynchronous message-passing model of
`CSLibExt.Computability.Distributed.AsyncMessagePassing`, with channels as multisets. The failure
detector enters through the protocol: the step of a process `p` at the tick `t` is a transition of
`forwarding (H p t)`, so that a computation event sends the set the module returns at that tick.
That model's admissible executions have no crashes and give every process infinitely many
computation events, so the runs, with crashes, are defined here, after Chandra and Toueg's
Section 2.5. Ticks are natural numbers, and at each tick at most one process takes a step. A step
either sends the module's current set to every process at once, as in the model of Chandra,
Hadzilacos and Toueg that Chandra and Toueg recall in their footnote 12, or receives one message;
Chandra and Toueg's Task 1 sends the set in a loop of steps, which a crash can cut short. Here
messages from a process that crashes need not be received.

The proofs follow Chandra and Toueg's Lemmas 3.1–3.3. A message in transit from `q` is a set that
`q`'s module returned at an earlier tick at which `q` had not crashed, and an output contains only
processes that such a set contains, which keeps the perpetual accuracy properties. Once no more
messages of some kind are sent, finitely many of them are in transit, and each one received leaves
the channels, so from some tick on none is received; this applies to the messages of a process that
crashes and to the messages that contain a given correct process, and gives strong completeness and
the eventual accuracy properties.

## References

* T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed systems*,
  Journal of the ACM 43(2):225–267, 1996, Sections 2.5, 2.6 and 3.
-/

@[expose] public section

namespace Cslib.Distributed.SuspectForwarding

open FailureDetector AsyncMessagePassing Filter

variable {P : Type*} [Fintype P]

open Classical in
/-- **The suspect-forwarding protocol.** For a set `s` of processes, `forwarding s` is the
protocol, on the complete network of the processes `P` with self-loops, whose process states and
messages are sets of processes; the state of a process is its output, initially empty. In a
computation event a process keeps its output and sends `s` to every process, itself included. When
a process receives one message `S` from a process `q`, its output becomes `(output ∪ S) \ {q}` and
it sends nothing; when it receives several messages at once, which a run never does, it makes this
update for each of them in turn, in some fixed order.

Source: introduced here, for the reduction algorithm of T. D. Chandra and S. Toueg, *Unreliable
failure detectors for reliable distributed systems*, Journal of the ACM 43(2):225–267, 1996,
Section 3, Figure 3, which is stated there with a Task 1 that queries the local failure detector
module and then sends the set it returns to all processes, and a Task 2 that receives one message
at a time. -/
noncomputable def forwarding (s : Set P) : Protocol (⊤ : Digraph P) (Set P) (Set P) where
  init _ := {∅}
  trans _ out A :=
    if A = 0 then (out, (Finset.univ : Finset P).val.map fun j => (j, s))
    else (A.toList.foldl (fun o x => (o ∪ x.2) \ {x.1}) out, 0)
  adj_of_mem_trans _ _ _ _ _ := trivial

open Classical in
/-- **Runs of suspect forwarding.** For a failure pattern `F` and a failure detector history `H`,
the configurations `C t` and the events `e t` at the ticks `t ∈ ℕ` form a run of suspect forwarding
when:

1. every output and every channel of `C 0` is empty;
2. at each tick `t` either no process takes a step, `e t` is `none` and `C (t + 1) = C t`, or a
   process `p` that has not crashed by `t` takes a step `e t = some ev` that receives at most one
   message and takes `C t` to `C (t + 1)` as a transition of `forwarding (H p t)`, so that a
   computation event of `p` sends the set its failure detector module returns at `t`;
3. every correct process takes infinitely many computation events;
4. every message in transit from a correct process to a correct process is received later: if the
   set `S` is in the channel from `q` to `r` at a tick, then an event of `r` at that tick or later
   receives `S` from `q`.

Messages from a process that crashes need not be received.

Source: introduced here, for the runs of T. D. Chandra and S. Toueg, *Unreliable failure detectors
for reliable distributed systems*, Journal of the ACM 43(2):225–267, 1996, Section 2.5, which are
stated there as tuples of a failure pattern, a failure detector history, an initial configuration,
a sequence of steps and their increasing times, in which each step receives at most one message,
queries the local failure detector module and sends at most one message, a process takes no step
after it crashes, and every correct process takes infinitely many steps and receives every message
sent to it. -/
structure IsRun (F : FailurePattern P) (H : History P) (C : ℕ → Config P (Set P) (Set P))
    (e : ℕ → Option (Event P (Set P))) : Prop where
  /-- Every output is initially empty. -/
  state_zero : ∀ p, (C 0).state p = ∅
  /-- Every channel is initially empty. -/
  chan_zero : ∀ p q, (C 0).chan p q = 0
  /-- A tick without a step leaves the configuration unchanged. -/
  idle : ∀ t, e t = none → C (t + 1) = C t
  /-- A step of `p` at `t` is a transition of the protocol for the set `H p t`. -/
  step : ∀ t ev, e t = some ev → (forwarding (H ev.proc t)).lts.Tr (C t) ev (C (t + 1))
  /-- A step receives at most one message. -/
  card_delivered_le : ∀ t ev, e t = some ev → Multiset.card ev.delivered ≤ 1
  /-- A process takes no step once it has crashed. -/
  not_crashed : ∀ t ev, e t = some ev → ev.proc ∉ F.crashedBy t
  /-- Every correct process takes infinitely many computation events. -/
  broadcast : ∀ p ∈ F.correct, ∀ T, ∃ t, T ≤ t ∧ e t = some ⟨p, 0⟩
  /-- Every message in transit between correct processes is received later. -/
  deliver : ∀ t q r S, q ∈ F.correct → r ∈ F.correct → S ∈ (C t).chan q r →
    ∃ t' ev, t ≤ t' ∧ e t' = some ev ∧ ev.proc = r ∧ (q, S) ∈ ev.delivered

/-- **The failure detector emulated by suspect forwarding.** For a failure detector `D`,
`emulated D` is the failure detector whose histories for a failure pattern `F` are the output
histories of the runs of suspect forwarding for `F` and some history of `D` for `F`: for each such
run, the history that gives, at each process and tick, the output of that process at that tick in
that run.

Source: introduced here, for the emulated failure detector of T. D. Chandra and S. Toueg,
*Unreliable failure detectors for reliable distributed systems*, Journal of the ACM 43(2):225–267,
1996, Section 2.6, which is stated there for any reduction algorithm, whose variable `output_p`
emulates the output of the new detector at `p`: the algorithm transforms `D` into `D'` if the output
history of each of its runs is a history of `D'` for the run's failure pattern. -/
def emulated (D : Detector P) : Detector P := fun F =>
  {H' | ∃ H ∈ D F, ∃ C e, IsRun F H C e ∧ H' = fun p t => (C t).state p}

/-! ### One step of the protocol -/

-- A computation event sends the set once to each process.
open Classical in
private theorem map_snd_filter_broadcast (s : Set P) (j : P) :
    (((Finset.univ : Finset P).val.map fun k => (k, s)).filter (·.1 = j)).map Prod.snd = {s} := by
  rw [Multiset.filter_map, Multiset.map_map]
  have h : Multiset.filter ((fun x : P × Set P => x.1 = j) ∘ fun k => (k, s))
      (Finset.univ : Finset P).val = {j} := by
    have := congrArg Finset.val (Finset.filter_eq' (Finset.univ : Finset P) j)
    simpa [Function.comp_def] using this
  rw [h]
  rfl

-- A computation event of `q` keeps the outputs and adds one copy of the set to each channel
-- from `q`.
open Classical in
theorem applyEvent_compute (s : Set P) (C : Config P (Set P) (Set P)) (q : P) :
    (forwarding s).applyEvent C ⟨q, 0⟩ =
      ⟨C.state, fun i j => if i = q then C.chan i j + {s} else C.chan i j⟩ := by
  ext1
  · simp [Protocol.applyEvent, forwarding]
  · funext i j
    by_cases hi : i = q
    · subst hi
      simp [Protocol.applyEvent, forwarding, map_snd_filter_broadcast]
    · simp [Protocol.applyEvent, forwarding, hi]

-- Receiving `S0` from `q0` updates the receiver's output and removes one copy of `S0` from the
-- channel.
open Classical in
theorem applyEvent_deliver (s : Set P) (C : Config P (Set P) (Set P)) (r q0 : P) (S0 : Set P) :
    (forwarding s).applyEvent C ⟨r, {(q0, S0)}⟩ =
      ⟨Function.update C.state r ((C.state r ∪ S0) \ {q0}),
        fun i j => if i = q0 ∧ j = r then C.chan i j - {S0} else C.chan i j⟩ := by
  ext1
  · simp [Protocol.applyEvent, forwarding]
  · funext i j
    by_cases hi : i = q0 <;> by_cases hj : j = r
    · subst hi hj
      simp [Protocol.applyEvent, forwarding, Multiset.filter_singleton]
    · simp [Protocol.applyEvent, forwarding, hj]
    · simp [Protocol.applyEvent, forwarding, Multiset.filter_singleton, hj, Ne.symm hi, hi]
    · simp [Protocol.applyEvent, forwarding, hj, hi]

namespace IsRun

variable {F : FailurePattern P} {H : History P} {C : ℕ → Config P (Set P) (Set P)}
  {e : ℕ → Option (Event P (Set P))}

-- A step of a run is a computation event or receives exactly one message.
theorem event_cases (hR : IsRun F H C e) {t : ℕ} {ev : Event P (Set P)} (h : e t = some ev) :
    (∃ q, ev = ⟨q, 0⟩) ∨ ∃ r q S, ev = ⟨r, {(q, S)}⟩ := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hR.card_delivered_le t ev h) with h0 | h1
  · exact Or.inl ⟨ev.proc, Event.ext rfl (Multiset.card_eq_zero.mp h0)⟩
  · obtain ⟨⟨q, S⟩, hqS⟩ := Multiset.card_eq_one.mp h1
    exact Or.inr ⟨ev.proc, q, S, Event.ext rfl hqS⟩

-- The configuration after a computation event.
open Classical in
theorem succ_of_compute (hR : IsRun F H C e) {t : ℕ} {q : P} (h : e t = some ⟨q, 0⟩) :
    C (t + 1) = ⟨(C t).state,
      fun i j => if i = q then (C t).chan i j + {H q t} else (C t).chan i j⟩ := by
  rw [(hR.step t _ h).2, applyEvent_compute]

-- The configuration after a delivery.
open Classical in
theorem succ_of_deliver (hR : IsRun F H C e) {t : ℕ} {r q : P} {S : Set P}
    (h : e t = some ⟨r, {(q, S)}⟩) :
    C (t + 1) = ⟨Function.update (C t).state r (((C t).state r ∪ S) \ {q}),
      fun i j => if i = q ∧ j = r then (C t).chan i j - {S} else (C t).chan i j⟩ := by
  rw [(hR.step t _ h).2, applyEvent_deliver]

-- A message received was in transit.
theorem mem_chan_of_deliver (hR : IsRun F H C e) {t : ℕ} {r q : P} {S : Set P}
    (h : e t = some ⟨r, {(q, S)}⟩) : S ∈ (C t).chan q r := by
  have h1 := (hR.step t _ h).1 q
  simp only [Multiset.filter_singleton, ite_true, Multiset.map_singleton] at h1
  exact Multiset.singleton_le.mp h1

-- A computation event of `q` puts its set in each channel from `q`.
theorem mem_chan_succ_of_compute (hR : IsRun F H C e) {t : ℕ} {q : P} (h : e t = some ⟨q, 0⟩)
    (r : P) : H q t ∈ (C (t + 1)).chan q r := by
  rw [hR.succ_of_compute h]
  simp

-- An event that receives the message `S` from `q` is the delivery of exactly that message.
theorem eq_of_mem_delivered (hR : IsRun F H C e) {t : ℕ} {ev : Event P (Set P)} {r q : P}
    {S : Set P} (h : e t = some ev) (hr : ev.proc = r) (hm : (q, S) ∈ ev.delivered) :
    ev = ⟨r, {(q, S)}⟩ := by
  rcases hR.event_cases h with ⟨q', rfl⟩ | ⟨r', q', S', rfl⟩
  · simp at hm
  · simp only [Multiset.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    simp only at hr
    rw [hr]

-- The output of `r` changes only when `r` receives a message.
theorem state_succ (hR : IsRun F H C e) (t : ℕ) (r : P) :
    (C (t + 1)).state r = (C t).state r ∨ ∃ q S, e t = some ⟨r, {(q, S)}⟩ ∧
      (C (t + 1)).state r = ((C t).state r ∪ S) \ {q} := by
  classical
  rcases he : e t with _ | ev
  · rw [hR.idle t he]
    exact Or.inl rfl
  · rcases hR.event_cases he with ⟨q, rfl⟩ | ⟨r', q, S, rfl⟩
    · rw [hR.succ_of_compute he]
      exact Or.inl rfl
    · rw [hR.succ_of_deliver he]
      by_cases hr : r = r'
      · subst hr
        exact Or.inr ⟨q, S, rfl, by simp⟩
      · exact Or.inl (by simp [Function.update_of_ne hr])

/-! ### What the messages and the outputs contain -/

-- A message in transit from `q` is a set that `q`'s module returned at an earlier computation
-- event of `q`.
theorem mem_chan (hR : IsRun F H C e) {t : ℕ} :
    ∀ {q r : P} {S : Set P}, S ∈ (C t).chan q r → ∃ t₀ < t, e t₀ = some ⟨q, 0⟩ ∧ S = H q t₀ := by
  induction t with
  | zero =>
    intro q r S h
    simp [hR.chan_zero] at h
  | succ t ih =>
    intro q r S h
    rcases he : e t with _ | ev
    · rw [hR.idle t he] at h
      obtain ⟨t₀, ht₀, h1, h2⟩ := ih h
      exact ⟨t₀, by omega, h1, h2⟩
    · rcases hR.event_cases he with ⟨q', rfl⟩ | ⟨r', q', S', rfl⟩
      · rw [hR.succ_of_compute he] at h
        simp only at h
        split_ifs at h with hq
        · rcases Multiset.mem_add.mp h with h | h
          · obtain ⟨t₀, ht₀, h1, h2⟩ := ih h
            exact ⟨t₀, by omega, h1, h2⟩
          · subst hq
            exact ⟨t, by omega, he, Multiset.mem_singleton.mp h⟩
        · obtain ⟨t₀, ht₀, h1, h2⟩ := ih h
          exact ⟨t₀, by omega, h1, h2⟩
      · rw [hR.succ_of_deliver he] at h
        simp only at h
        split_ifs at h
        · obtain ⟨t₀, ht₀, h1, h2⟩ := ih (Multiset.mem_of_le (Multiset.sub_le_self _ _) h)
          exact ⟨t₀, by omega, h1, h2⟩
        · obtain ⟨t₀, ht₀, h1, h2⟩ := ih h
          exact ⟨t₀, by omega, h1, h2⟩

-- An output contains only processes that the module of some process returned at an earlier
-- computation event of that process.
theorem mem_state (hR : IsRun F H C e) {t : ℕ} :
    ∀ {r p : P}, p ∈ (C t).state r → ∃ t₀ < t, ∃ q, e t₀ = some ⟨q, 0⟩ ∧ p ∈ H q t₀ := by
  induction t with
  | zero =>
    intro r p h
    simp [hR.state_zero] at h
  | succ t ih =>
    intro r p h
    rcases hR.state_succ t r with h' | ⟨q, S, he, h'⟩
    · rw [h'] at h
      obtain ⟨t₀, ht₀, q, h1, h2⟩ := ih h
      exact ⟨t₀, by omega, q, h1, h2⟩
    · rw [h'] at h
      rcases (Set.mem_sdiff_singleton.mp h).1 with h | h
      · obtain ⟨t₀, ht₀, q, h1, h2⟩ := ih h
        exact ⟨t₀, by omega, q, h1, h2⟩
      · obtain ⟨t₀, ht₀, h1, h2⟩ := hR.mem_chan (hR.mem_chan_of_deliver he)
        exact ⟨t₀, by omega, q, h1, h2 ▸ h⟩

/-! ### Messages that stop being sent stop arriving -/

-- The number of messages in transit whose sender and content satisfy `φ`.
open Classical in
private noncomputable def inFlight (c : Config P (Set P) (Set P)) (φ : P → Set P → Prop) : ℕ :=
  ∑ x : P × P, (c.chan x.1 x.2).countP (φ x.1)

omit [Fintype P] in
open Classical in
private theorem countP_singleton (p : Set P → Prop) (S : Set P) :
    ({S} : Multiset (Set P)).countP p = if p S then 1 else 0 := by
  rw [← Multiset.cons_zero, Multiset.countP_cons, Multiset.countP_zero, zero_add]

-- Each tick at which no message satisfying `φ` is sent lowers their number by the number
-- received.
open Classical in
private theorem inFlight_succ (hR : IsRun F H C e) (φ : P → Set P → Prop) {t : ℕ}
    (hφ : ∀ q, e t = some ⟨q, 0⟩ → ¬ φ q (H q t)) :
    inFlight (C (t + 1)) φ +
        (if ∃ ev, e t = some ev ∧ ∃ x ∈ ev.delivered, φ x.1 x.2 then 1 else 0) =
      inFlight (C t) φ := by
  rcases he : e t with _ | ev
  · rw [hR.idle t he]
    simp
  · rcases hR.event_cases he with ⟨q, rfl⟩ | ⟨r, q, S, rfl⟩
    · have hnot := hφ q he
      have hno : ¬ ∃ ev', some (⟨q, 0⟩ : Event P (Set P)) = some ev' ∧
          ∃ x ∈ ev'.delivered, φ x.1 x.2 := by
        rintro ⟨ev', hev', x, hx, -⟩
        cases hev'
        simp at hx
      rw [ite_eq_right hno, add_zero, hR.succ_of_compute he]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only
      split_ifs with hx
      · subst hx
        rw [Multiset.countP_add, countP_singleton, ite_eq_right hnot, add_zero]
      · rfl
    · have hcond : (∃ ev', some (⟨r, {(q, S)}⟩ : Event P (Set P)) = some ev' ∧
          ∃ x ∈ ev'.delivered, φ x.1 x.2) ↔ φ q S := by
        constructor
        · rintro ⟨ev', hev', x, hx, hφx⟩
          cases hev'
          simp only [Multiset.mem_singleton] at hx
          subst hx
          exact hφx
        · intro h
          exact ⟨_, rfl, (q, S), Multiset.mem_singleton_self _, h⟩
      have hS := hR.mem_chan_of_deliver he
      rw [hR.succ_of_deliver he]
      simp only [inFlight]
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (q, r)),
        ← Finset.sum_erase_add _ _ (Finset.mem_univ (q, r))]
      have hrest : ∑ x ∈ Finset.univ.erase (q, r),
          (if x.1 = q ∧ x.2 = r then (C t).chan x.1 x.2 - {S} else (C t).chan x.1 x.2).countP
            (φ x.1) = ∑ x ∈ Finset.univ.erase (q, r), ((C t).chan x.1 x.2).countP (φ x.1) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hne : ¬ (x.1 = q ∧ x.2 = r) := fun h =>
          (Finset.mem_erase.mp hx).1 (Prod.ext h.1 h.2)
        rw [ite_eq_right hne]
      rw [hrest, ite_eq_left (show (q, r).1 = q ∧ (q, r).2 = r from ⟨rfl, rfl⟩)]
      simp only
      rw [Multiset.countP_sub (Multiset.singleton_le.mpr hS), countP_singleton]
      have hle : (if φ q S then 1 else 0) ≤ ((C t).chan q r).countP (φ q) := by
        rw [← countP_singleton]
        exact Multiset.countP_le_of_le _ (Multiset.singleton_le.mpr hS)
      by_cases hφqS : φ q S
      · rw [ite_eq_left (hcond.mpr hφqS), ite_eq_left hφqS]
        rw [ite_eq_left hφqS] at hle
        rw [add_assoc, Nat.sub_add_cancel hle]
      · rw [ite_eq_right (fun h => hφqS (hcond.mp h)), ite_eq_right hφqS]
        simp

-- If from some tick on no message satisfying `φ` is sent, then from some tick on none is
-- received.
theorem eventually_not_delivered (hR : IsRun F H C e) (φ : P → Set P → Prop) {T₀ : ℕ}
    (hφ : ∀ t, T₀ ≤ t → ∀ q, e t = some ⟨q, 0⟩ → ¬ φ q (H q t)) :
    ∃ T₁, ∀ t, T₁ ≤ t → ∀ ev, e t = some ev → ∀ x ∈ ev.delivered, ¬ φ x.1 x.2 := by
  classical
  let del : ℕ → Prop := fun t => ∃ ev, e t = some ev ∧ ∃ x ∈ ev.delivered, φ x.1 x.2
  let cnt : ℕ → ℕ := fun k => ((Finset.range k).filter fun i => del (T₀ + i)).card
  have hsum : ∀ k, cnt k + inFlight (C (T₀ + k)) φ = inFlight (C T₀) φ := by
    intro k
    induction k with
    | zero => simp [cnt]
    | succ k ih =>
      have hstep := inFlight_succ hR φ (t := T₀ + k) (hφ (T₀ + k) (by omega))
      have hc : cnt (k + 1) = cnt k + (if del (T₀ + k) then 1 else 0) := by
        simp only [cnt, Finset.range_add_one, Finset.filter_insert]
        split_ifs with h
        · rw [Finset.card_insert_of_notMem (by simp)]
        · rw [add_zero]
      rw [hc, show T₀ + (k + 1) = T₀ + k + 1 by omega]
      have : (if del (T₀ + k) then 1 else 0) =
          (if ∃ ev, e (T₀ + k) = some ev ∧ ∃ x ∈ ev.delivered, φ x.1 x.2 then 1 else 0) := rfl
      omega
  have hbound : ∀ k, cnt k ≤ inFlight (C T₀) φ := fun k => by
    have := hsum k
    omega
  by_contra hcon
  push Not at hcon
  have hgrow : ∀ m, ∃ k, m ≤ cnt k := by
    intro m
    induction m with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ m ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨t, ht, ev, hev, x, hx, hφx⟩ := hcon (T₀ + k)
      refine ⟨t - T₀ + 1, ?_⟩
      have hsub : (Finset.range k).filter (fun i => del (T₀ + i)) ⊂
          (Finset.range (t - T₀ + 1)).filter (fun i => del (T₀ + i)) := by
        refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨t - T₀, ?_, ?_⟩
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          exact ⟨by omega, hi.2⟩
        · simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ev, ?_, x, hx, hφx⟩
          rwa [show T₀ + (t - T₀) = t by omega]
        · simp only [Finset.mem_filter, Finset.mem_range]
          omega
      have := Finset.card_lt_card hsub
      simp only [cnt] at hk ⊢
      omega
  obtain ⟨k, hk⟩ := hgrow (inFlight (C T₀) φ + 1)
  have := hbound k
  omega

/-! ### The three properties of Chandra and Toueg -/

-- From some tick on, every process that crashes has crashed.
omit [Fintype P] in
private theorem exists_crashedBy [Finite P] (F : FailurePattern P) :
    ∃ T, ∀ q ∈ F.crashed, q ∈ F.crashedBy T := by
  have h : ∀ᶠ t in atTop, ∀ q : P, q ∈ F.crashed → q ∈ F.crashedBy t := by
    refine eventually_all.mpr fun q => ?_
    by_cases hq : q ∈ F.crashed
    · obtain ⟨c, hc⟩ := hq
      exact eventually_atTop.mpr ⟨c, fun t ht _ => F.mono ht hc⟩
    · exact Eventually.of_forall fun _ h => absurd h hq
  obtain ⟨T, hT⟩ := eventually_atTop.mp h
  exact ⟨T, hT T le_rfl⟩

-- A process that takes a step after every crash is correct.
private theorem mem_correct_of_step (hR : IsRun F H C e) {T t : ℕ}
    (hT : ∀ q ∈ F.crashed, q ∈ F.crashedBy T) (ht : T ≤ t) {ev : Event P (Set P)}
    (h : e t = some ev) : ev.proc ∈ F.correct := by
  intro s hs
  exact hR.not_crashed t ev h (F.mono ht (hT _ ⟨s, hs⟩))

-- Chandra and Toueg's Lemma 3.1 for one receiver: if from some tick on a correct process `q`
-- suspects a process `p` that crashes, then from some tick on the correct process `r` suspects `p`
-- in its output.
theorem eventually_mem_state (hR : IsRun F H C e) {p q r : P} (hp : p ∈ F.crashed)
    (hq : q ∈ F.correct) (hr : r ∈ F.correct) {T : ℕ} (hT : ∀ t, T ≤ t → p ∈ H q t) :
    ∃ T', ∀ t, T' ≤ t → p ∈ (C t).state r := by
  obtain ⟨c, hc⟩ := hp
  obtain ⟨T₁, hT₁⟩ := hR.eventually_not_delivered (fun q' _ => q' = p) (T₀ := c)
    fun t ht q' he hq' => hR.not_crashed t _ he (hq' ▸ F.mono ht hc)
  obtain ⟨t₂, ht₂, he₂⟩ := hR.broadcast q hq (max T T₁)
  obtain ⟨t₃, ev, ht₃, he₃, hproc, hmem⟩ :=
    hR.deliver (t₂ + 1) q r (H q t₂) hq hr (hR.mem_chan_succ_of_compute he₂ r)
  rw [hR.eq_of_mem_delivered he₃ hproc hmem] at he₃
  have hpq : p ≠ q := fun h => hq c (h ▸ hc)
  have hbase : p ∈ (C (t₃ + 1)).state r := by
    rcases hR.state_succ t₃ r with h | ⟨q', S', he', h⟩
    · rw [hR.succ_of_deliver he₃] at h
      simp at h
      rw [hR.succ_of_deliver he₃]
      simp only [Function.update_self]
      exact Set.mem_sdiff_singleton.mpr ⟨Or.inr (hT t₂ (le_of_max_le_left ht₂)), hpq⟩
    · rw [he₃] at he'
      simp only [Option.some.injEq, Event.mk.injEq, Multiset.singleton_inj, Prod.mk.injEq,
        true_and] at he'
      obtain ⟨rfl, rfl⟩ := he'
      rw [h]
      exact Set.mem_sdiff_singleton.mpr ⟨Or.inr (hT t₂ (le_of_max_le_left ht₂)), hpq⟩
  have hall : ∀ d, p ∈ (C (t₃ + 1 + d)).state r := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      rw [show t₃ + 1 + (d + 1) = t₃ + 1 + d + 1 by omega]
      rcases hR.state_succ (t₃ + 1 + d) r with h | ⟨q', S', he', h⟩
      · rw [h]
        exact ih
      · rw [h]
        have hq'p : ¬ q' = p :=
          hT₁ (t₃ + 1 + d) (by omega) _ he' (q', S') (Multiset.mem_singleton_self _)
        exact Set.mem_sdiff_singleton.mpr ⟨Or.inl ih, fun h' => hq'p h'.symm⟩
  refine ⟨t₃ + 1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hall d

-- Chandra and Toueg's Lemma 3.3 for one receiver: if from some tick on no correct process
-- suspects a correct process `p`, then from some tick on the correct process `r` does not suspect
-- `p` in its output.
theorem eventually_not_mem_state (hR : IsRun F H C e) {p r : P} (hp : p ∈ F.correct)
    (hr : r ∈ F.correct) {T : ℕ} (hT : ∀ t, T ≤ t → ∀ q ∈ F.correct, p ∉ H q t) :
    ∃ T', ∀ t, T' ≤ t → p ∉ (C t).state r := by
  obtain ⟨Tc, hTc⟩ := exists_crashedBy F
  obtain ⟨T₁, hT₁⟩ := hR.eventually_not_delivered (fun _ S => p ∈ S) (T₀ := max T Tc)
    fun t ht q he => hT t (le_of_max_le_left ht) q
      (hR.mem_correct_of_step hTc (le_of_max_le_right ht) he)
  obtain ⟨t₂, ht₂, he₂⟩ := hR.broadcast p hp T₁
  obtain ⟨t₃, ev, ht₃, he₃, hproc, hmem⟩ :=
    hR.deliver (t₂ + 1) p r (H p t₂) hp hr (hR.mem_chan_succ_of_compute he₂ r)
  rw [hR.eq_of_mem_delivered he₃ hproc hmem] at he₃
  have hbase : p ∉ (C (t₃ + 1)).state r := by
    rw [hR.succ_of_deliver he₃]
    simp
  have hall : ∀ d, p ∉ (C (t₃ + 1 + d)).state r := by
    intro d
    induction d with
    | zero => simpa using hbase
    | succ d ih =>
      rw [show t₃ + 1 + (d + 1) = t₃ + 1 + d + 1 by omega]
      rcases hR.state_succ (t₃ + 1 + d) r with h | ⟨q', S', he', h⟩
      · rw [h]
        exact ih
      · rw [h]
        have hpS : p ∉ S' :=
          hT₁ (t₃ + 1 + d) (by omega) _ he' (q', S') (Multiset.mem_singleton_self _)
        intro h'
        rcases (Set.mem_sdiff_singleton.mp h').1 with h' | h'
        · exact ih h'
        · exact hpS h'
  refine ⟨t₃ + 1, fun t ht => ?_⟩
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le ht
  exact hall d

end IsRun

/-! ### The emulated detector -/

-- A property that holds from some tick on for each element of a finite type holds from some tick
-- on for all of them.
private theorem exists_forall_ge {ι : Type*} [Finite ι] {Q : ι → ℕ → Prop}
    (h : ∀ i, ∃ T, ∀ t, T ≤ t → Q i t) : ∃ T, ∀ t, T ≤ t → ∀ i, Q i t :=
  eventually_atTop.mp (eventually_all.mpr fun i => eventually_atTop.mpr (h i))

-- Strong completeness implies weak completeness, since some process is correct.
omit [Fintype P] in
private theorem weakCompleteness_of_strongCompleteness [Finite P] {D : Detector P}
    (h : D.StrongCompleteness) : D.WeakCompleteness := by
  intro F H hH
  obtain ⟨T, hT⟩ := h F H hH
  obtain ⟨q, hq⟩ := F.exists_correct
  exact ⟨T, fun p hp => ⟨q, hq, fun t ht => hT p hp q hq t ht⟩⟩

/-- **Suspect forwarding strengthens completeness and preserves accuracy.** Let `D` be a failure
detector on a finite set of processes, and `emulated D` the failure detector emulated by suspect
forwarding. Then:

1. if `D` satisfies weak completeness, then `emulated D` satisfies strong completeness;
2. if `D` satisfies strong accuracy, weak accuracy, eventual strong accuracy or eventual weak
   accuracy, then so does `emulated D`;
3. if `D` is in the class `Q`, `W`, `◇Q` or `◇W`, then `emulated D` is in the class `P`, `S`, `◇P`
   or `◇S`, respectively.

Source's version: Chandra and Toueg prove, for every run, the property P1 for each process that
crashes, P2 for each process and each time, and P3 for each correct process (Lemmas 3.1–3.3), and
state part 3 as the reducibility relations `Q ⪰ P`, `W ⪰ S`, `◇Q ⪰ ◇P` and `◇W ⪰ ◇S`
(Theorem 3.4); parts 1 and 2 are the steps of its proof.

Source: T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed
systems*, Journal of the ACM 43(2):225–267, 1996, Section 3: Figure 3, the properties P1–P3,
Lemmas 3.1–3.3 and Theorem 3.4. -/
theorem suspect_forwarding (D : Detector P) :
    (D.WeakCompleteness → (emulated D).StrongCompleteness) ∧
    (D.StrongAccuracy → (emulated D).StrongAccuracy) ∧
    (D.WeakAccuracy → (emulated D).WeakAccuracy) ∧
    (D.EventualStrongAccuracy → (emulated D).EventualStrongAccuracy) ∧
    (D.EventualWeakAccuracy → (emulated D).EventualWeakAccuracy) ∧
    (D ∈ DetectorClass.q.detectors → emulated D ∈ DetectorClass.perfect.detectors) ∧
    (D ∈ DetectorClass.weak.detectors → emulated D ∈ DetectorClass.strong.detectors) ∧
    (D ∈ DetectorClass.eventuallyQ.detectors →
      emulated D ∈ DetectorClass.eventuallyPerfect.detectors) ∧
    (D ∈ DetectorClass.eventuallyWeak.detectors →
      emulated D ∈ DetectorClass.eventuallyStrong.detectors) := by
  have hcomp : D.WeakCompleteness → (emulated D).StrongCompleteness := by
    rintro hD F _ ⟨H, hH, C, e, hR, rfl⟩
    obtain ⟨T, hT⟩ := hD F H hH
    obtain ⟨T', hT'⟩ := exists_forall_ge (ι := P × P)
      (Q := fun x t => x.1 ∈ F.crashed → x.2 ∈ F.correct → x.1 ∈ (C t).state x.2) fun x => by
        by_cases h : x.1 ∈ F.crashed ∧ x.2 ∈ F.correct
        · obtain ⟨q, hq, hpq⟩ := hT x.1 h.1
          obtain ⟨T', hT'⟩ := hR.eventually_mem_state h.1 hq h.2 (T := T) hpq
          exact ⟨T', fun t ht _ _ => hT' t ht⟩
        · exact ⟨0, fun t _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
    exact ⟨T', fun p hp q hq t ht => hT' t ht (p, q) hp hq⟩
  have hsacc : D.StrongAccuracy → (emulated D).StrongAccuracy := by
    rintro hD F _ ⟨H, hH, C, e, hR, rfl⟩ t p q hp _ hmem
    obtain ⟨t₀, ht₀, q', he, hpq'⟩ := hR.mem_state hmem
    exact hD F H hH t₀ p q' (fun h => hp (F.mono ht₀.le h)) (hR.not_crashed t₀ _ he) hpq'
  have hwacc : D.WeakAccuracy → (emulated D).WeakAccuracy := by
    rintro hD F _ ⟨H, hH, C, e, hR, rfl⟩
    obtain ⟨p, hp, hpH⟩ := hD F H hH
    refine ⟨p, hp, fun t q _ hmem => ?_⟩
    obtain ⟨t₀, -, q', he, hpq'⟩ := hR.mem_state hmem
    exact hpH t₀ q' (hR.not_crashed t₀ _ he) hpq'
  have hesacc : D.EventualStrongAccuracy → (emulated D).EventualStrongAccuracy := by
    rintro hD F _ ⟨H, hH, C, e, hR, rfl⟩
    obtain ⟨T, hT⟩ := hD F H hH
    obtain ⟨T', hT'⟩ := exists_forall_ge (ι := P × P)
      (Q := fun x t => x.1 ∈ F.correct → x.2 ∈ F.correct → x.1 ∉ (C t).state x.2) fun x => by
        by_cases h : x.1 ∈ F.correct ∧ x.2 ∈ F.correct
        · obtain ⟨T', hT'⟩ := hR.eventually_not_mem_state h.1 h.2 (T := T)
            fun t ht q hq => hT t ht x.1 h.1 q hq
          exact ⟨T', fun t ht _ _ => hT' t ht⟩
        · exact ⟨0, fun t _ h1 h2 => absurd ⟨h1, h2⟩ h⟩
    exact ⟨T', fun t ht p hp q hq => hT' t ht (p, q) hp hq⟩
  have hewacc : D.EventualWeakAccuracy → (emulated D).EventualWeakAccuracy := by
    rintro hD F _ ⟨H, hH, C, e, hR, rfl⟩
    obtain ⟨T, p, hp, hT⟩ := hD F H hH
    obtain ⟨T', hT'⟩ := exists_forall_ge (ι := P)
      (Q := fun r t => r ∈ F.correct → p ∉ (C t).state r) fun r => by
        by_cases hr : r ∈ F.correct
        · obtain ⟨T', hT'⟩ := hR.eventually_not_mem_state hp hr (T := T) hT
          exact ⟨T', fun t ht _ => hT' t ht⟩
        · exact ⟨0, fun t _ h => absurd h hr⟩
    exact ⟨T', p, hp, fun t ht q hq => hT' t ht q hq⟩
  refine ⟨hcomp, hsacc, hwacc, hesacc, hewacc, ?_, ?_, ?_, ?_⟩
  · exact fun h => ⟨hcomp h.1, hsacc h.2⟩
  · exact fun h => ⟨hcomp h.1, hwacc h.2⟩
  · exact fun h => ⟨hcomp h.1, hesacc h.2⟩
  · exact fun h => ⟨hcomp h.1, hewacc h.2⟩

/-- **The classes with weak and with strong completeness are equivalent.** On a finite set of
processes, the classes `P`, `S`, `◇P` and `◇S` are contained in `Q`, `W`, `◇Q` and `◇W`,
respectively, and suspect forwarding turns each failure detector of `Q`, `W`, `◇Q` and `◇W` into one
of `P`, `S`, `◇P` and `◇S`, respectively.

Source's version: Chandra and Toueg state `P ≅ Q`, `S ≅ W`, `◇P ≅ ◇Q` and `◇S ≅ ◇W` for the
equivalence of classes under reducibility; the inclusions stand for their trivial reduction, in
which each process copies the output of its module (Observation 2.6.1), and the other half is
their Theorem 3.4.

Source: T. D. Chandra and S. Toueg, *Unreliable failure detectors for reliable distributed
systems*, Journal of the ACM 43(2):225–267, 1996, Section 2.6, Observation 2.6.1, and Section 3,
Corollary 3.5. -/
theorem detectors_subset_and_emulated_mem :
    ((DetectorClass.perfect.detectors : Set (Detector P)) ⊆ DetectorClass.q.detectors ∧
      ∀ D ∈ (DetectorClass.q.detectors : Set (Detector P)),
        emulated D ∈ DetectorClass.perfect.detectors) ∧
    ((DetectorClass.strong.detectors : Set (Detector P)) ⊆ DetectorClass.weak.detectors ∧
      ∀ D ∈ (DetectorClass.weak.detectors : Set (Detector P)),
        emulated D ∈ DetectorClass.strong.detectors) ∧
    ((DetectorClass.eventuallyPerfect.detectors : Set (Detector P)) ⊆
        DetectorClass.eventuallyQ.detectors ∧
      ∀ D ∈ (DetectorClass.eventuallyQ.detectors : Set (Detector P)),
        emulated D ∈ DetectorClass.eventuallyPerfect.detectors) ∧
    ((DetectorClass.eventuallyStrong.detectors : Set (Detector P)) ⊆
        DetectorClass.eventuallyWeak.detectors ∧
      ∀ D ∈ (DetectorClass.eventuallyWeak.detectors : Set (Detector P)),
        emulated D ∈ DetectorClass.eventuallyStrong.detectors) :=
  ⟨⟨fun _ h => ⟨weakCompleteness_of_strongCompleteness h.1, h.2⟩,
      fun D => (suspect_forwarding D).2.2.2.2.2.1⟩,
    ⟨fun _ h => ⟨weakCompleteness_of_strongCompleteness h.1, h.2⟩,
      fun D => (suspect_forwarding D).2.2.2.2.2.2.1⟩,
    ⟨fun _ h => ⟨weakCompleteness_of_strongCompleteness h.1, h.2⟩,
      fun D => (suspect_forwarding D).2.2.2.2.2.2.2.1⟩,
    ⟨fun _ h => ⟨weakCompleteness_of_strongCompleteness h.1, h.2⟩,
      fun D => (suspect_forwarding D).2.2.2.2.2.2.2.2⟩⟩

/-! ### Runs exist -/

-- A message in transit stays in transit until it is received.
open Classical in
private theorem mem_chan_or_received {H : History P} {C : ℕ → Config P (Set P) (Set P)}
    {e : ℕ → Option (Event P (Set P))} (hidle : ∀ t, e t = none → C (t + 1) = C t)
    (hstep : ∀ t ev, e t = some ev → (forwarding (H ev.proc t)).lts.Tr (C t) ev (C (t + 1)))
    {t : ℕ} {q r : P} {S : Set P} (h : S ∈ (C t).chan q r) (d : ℕ) :
    S ∈ (C (t + d)).chan q r ∨
      ∃ t' ev, t ≤ t' ∧ t' < t + d ∧ e t' = some ev ∧ ev.proc = r ∧ (q, S) ∈ ev.delivered := by
  induction d with
  | zero => exact Or.inl h
  | succ d ih =>
    rcases ih with ih | ⟨t', ev, h1, h2, h3, h4, h5⟩
    · rcases he : e (t + d) with _ | ev
      · rw [show t + (d + 1) = t + d + 1 by omega, hidle _ he]
        exact Or.inl ih
      · rcases Protocol.mem_chan_of_lts_tr (hstep _ ev he) ih with h' | ⟨h1, h2⟩
        · rw [show t + (d + 1) = t + d + 1 by omega]
          exact Or.inl h'
        · exact Or.inr ⟨t + d, ev, by omega, by omega, he, h1, h2⟩
    · exact Or.inr ⟨t', ev, h1, by omega, h3, h4, h5⟩

-- An enumeration of a finite nonempty type that names each element infinitely often: main's private
-- `AsyncMessagePassing.sched` and `exists_sched_eq`, for any finite type.
private noncomputable def enum (α : Type*) [Fintype α] [Nonempty α] (k : ℕ) : α :=
  (Fintype.equivFin α).symm ⟨k % Fintype.card α, Nat.mod_lt _ Fintype.card_pos⟩

private theorem exists_enum_eq {α : Type*} [Fintype α] [Nonempty α] (a : α) (N : ℕ) :
    ∃ k, N ≤ k ∧ enum α k = a := by
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  refine ⟨Fintype.equivFin α a + N * Fintype.card α,
    Nat.le_add_left_of_le (Nat.le_mul_of_pos_right N hpos), ?_⟩
  rw [enum, Equiv.symm_apply_eq]
  ext
  simp only [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (Fintype.equivFin α a).isLt]

section Construction

variable [Nonempty P]

-- The step at the tick `k` of the constructed run: at even ticks the enumerated process sends, if
-- it has not crashed; at odd ticks the enumerated receiver receives the enumerated message from
-- the enumerated sender, if it has not crashed and the message is in transit.
open Classical in
private noncomputable def schedEvent (F : FailurePattern P) (k : ℕ)
    (c : Config P (Set P) (Set P)) : Option (Event P (Set P)) :=
  if k % 2 = 0 then
    if enum P (k / 2) ∈ F.crashedBy k then none else some ⟨enum P (k / 2), 0⟩
  else
    let x := enum (P × P × Set P) (k / 2)
    if x.1 ∉ F.crashedBy k ∧ x.2.2 ∈ c.chan x.2.1 x.1 then some ⟨x.1, {(x.2.1, x.2.2)}⟩
    else none

-- The configurations of the constructed run.
open Classical in
private noncomputable def schedConfig (F : FailurePattern P) (H : History P) :
    ℕ → Config P (Set P) (Set P)
  | 0 => ⟨fun _ => ∅, fun _ _ => 0⟩
  | k + 1 =>
    match schedEvent F k (schedConfig F H k) with
    | none => schedConfig F H k
    | some ev => (forwarding (H ev.proc k)).applyEvent (schedConfig F H k) ev

-- A step of the constructed run is a computation event of the enumerated process at an even
-- tick, or the delivery of the enumerated message at an odd tick.
private theorem schedEvent_cases {F : FailurePattern P} {k : ℕ} {c : Config P (Set P) (Set P)}
    {ev : Event P (Set P)} (h : schedEvent F k c = some ev) :
    (k % 2 = 0 ∧ enum P (k / 2) ∉ F.crashedBy k ∧ ev = ⟨enum P (k / 2), 0⟩) ∨
      (k % 2 ≠ 0 ∧ (enum (P × P × Set P) (k / 2)).1 ∉ F.crashedBy k ∧
        (enum (P × P × Set P) (k / 2)).2.2 ∈
          c.chan (enum (P × P × Set P) (k / 2)).2.1 (enum (P × P × Set P) (k / 2)).1 ∧
        ev = ⟨(enum (P × P × Set P) (k / 2)).1,
          {((enum (P × P × Set P) (k / 2)).2.1, (enum (P × P × Set P) (k / 2)).2.2)}⟩) := by
  unfold schedEvent at h
  by_cases h1 : k % 2 = 0
  · rw [ite_eq_left h1] at h
    by_cases h2 : enum P (k / 2) ∈ F.crashedBy k
    · rw [ite_eq_left h2] at h
      cases h
    · rw [ite_eq_right h2] at h
      exact Or.inl ⟨h1, h2, (Option.some.inj h).symm⟩
  · rw [ite_eq_right h1] at h
    dsimp only at h
    by_cases h3 : (enum (P × P × Set P) (k / 2)).1 ∉ F.crashedBy k ∧
        (enum (P × P × Set P) (k / 2)).2.2 ∈
          c.chan (enum (P × P × Set P) (k / 2)).2.1 (enum (P × P × Set P) (k / 2)).1
    · rw [ite_eq_left h3] at h
      exact Or.inr ⟨h1, h3.1, h3.2, (Option.some.inj h).symm⟩
    · rw [ite_eq_right h3] at h
      cases h

end Construction

/-- **Every failure pattern and history admit a run of suspect forwarding.** For every failure
pattern `F` on a finite set of processes and every failure detector history `H`, some
configurations and events form a run of suspect forwarding for `F` and `H`.

It shows that the conditions on runs can be met, so that `emulated D` has a history for `F`
whenever `D` does.

Source: derived here, for the runs of T. D. Chandra and S. Toueg, *Unreliable failure detectors
for reliable distributed systems*, Journal of the ACM 43(2):225–267, 1996, Section 2.5, which does
not state that runs exist. -/
theorem exists_isRun (F : FailurePattern P) (H : History P) :
    ∃ C e, IsRun F H C e := by
  classical
  have : Nonempty P := ⟨F.exists_correct.choose⟩
  let C := schedConfig F H
  let e : ℕ → Option (Event P (Set P)) := fun k => schedEvent F k (C k)
  have hC : ∀ t, C (t + 1) = match e t with
      | none => C t
      | some ev => (forwarding (H ev.proc t)).applyEvent (C t) ev := fun t => rfl
  have hidle : ∀ t, e t = none → C (t + 1) = C t := by
    intro t ht
    rw [hC t, ht]
  have hstep : ∀ t ev, e t = some ev → (forwarding (H ev.proc t)).lts.Tr (C t) ev (C (t + 1)) := by
    intro t ev ht
    refine ⟨fun i => ?_, by rw [hC t, ht]⟩
    rcases schedEvent_cases ht with ⟨-, -, rfl⟩ | ⟨-, -, h3, rfl⟩
    · simp only [Multiset.filter_zero, Multiset.map_zero]
      exact Multiset.zero_le _
    · simp only [Multiset.filter_singleton]
      split_ifs with hi
      · rw [Multiset.map_singleton, Multiset.singleton_le, ← hi]
        exact h3
      · convert Multiset.zero_le ((C t).chan i _) using 1
        simp
  refine ⟨C, e, ⟨fun _ => rfl, fun _ _ => rfl, hidle, hstep, ?_, ?_, ?_, ?_⟩⟩
  · intro t ev ht
    rcases schedEvent_cases ht with ⟨-, -, rfl⟩ | ⟨-, -, -, rfl⟩ <;> simp
  · intro t ev ht
    rcases schedEvent_cases ht with ⟨-, h2, rfl⟩ | ⟨-, h2, -, rfl⟩
    · exact h2
    · exact h2
  · intro p hp T
    obtain ⟨k, hk, hkp⟩ := exists_enum_eq p T
    refine ⟨2 * k, by omega, ?_⟩
    have h2 : 2 * k / 2 = k := by omega
    simp [e, schedEvent, h2, hkp, hp (2 * k)]
  · intro t q r S _ hr hS
    obtain ⟨k, hk, hkx⟩ := exists_enum_eq (r, q, S) t
    rcases mem_chan_or_received hidle hstep hS (2 * k + 1 - t) with h | ⟨t', ev, h1, -, h3, h4, h5⟩
    · refine ⟨2 * k + 1, ⟨r, {(q, S)}⟩, by omega, ?_, rfl, Multiset.mem_singleton_self _⟩
      rw [show t + (2 * k + 1 - t) = 2 * k + 1 by omega] at h
      have h2 : (2 * k + 1) / 2 = k := by omega
      simp [e, schedEvent, h2, hkx, hr (2 * k + 1), h]
    · exact ⟨t', ev, h1, h3, h4, h5⟩

end Cslib.Distributed.SuspectForwarding
