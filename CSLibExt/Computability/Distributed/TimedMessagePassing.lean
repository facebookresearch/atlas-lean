/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Defs
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Timed message-passing runs

A timed message-passing run is a candidate clock history (`History`) satisfying
`History.WellFormed`. For `n` processors on a complete network, a `History` records the initial
local state of each processor before tick `0` together with a finite list of steps at each clock
tick, with no processor repeated in a tick when the history is well-formed. The external clock is
indexed by `ℕ`, starting at `0`, and may have idle ticks. The order of each tick's list linearizes
steps within that tick: a receive may take a message sent earlier in the same tick's list, but not
later. This within-tick ordering is an explicit modeling convention, not a linearization theorem
from the source paper.

A send's `Position` identifies its occurrence, so distinct sends with identical sender, recipient
and payload remain distinct. An `Action.receive` stores a raw finite set of `Position` addresses;
`History.WellFormed` enforces that every address listed by a receive is a pending send to that
receiver. The local protocol receives an unordered multiset of `(sender, payload)` pairs, retaining
multiplicity while discarding recipients and not exposing the clock or occurrence addresses. An
application may include protocol-visible tags in its payloads. Neither send/receive omissions nor a
distinction between delivery and receipt are modeled. Decision values and their irreversibility are
not modeled separately.

* `History.stateBefore` tracks a processor's state before each tick from `initial` and the first
  matching step at each earlier tick. `History.Conforms` checks a processor's initial state and
  every step against the protocol instruction at its tick-start state (`stateBefore`), without
  assuming `WellFormed`.
* `History.Correct` requires `Conforms` together with steps at arbitrarily late ticks;
  `History.Lost` requires an actual send, receives by its intended recipient at arbitrarily late
  ticks, and no delivery of that occurrence. Both target infinite clock histories (which may still
  contain only finitely many steps); there is no separate finite-run correctness predicate.
* `History.CommunicationBound` requires `0 < Δ` and is conditional on a send and a sufficiently
  late receive by the addressee both lying in `I`. `History.ProcessorBound` requires `0 < Φ` and
  checks that, for every complete half-open window `Set.Ico t (t + Φ) ⊆ I` and every correct
  processor, that processor takes a step at some tick in the window. Both take an arbitrary tick
  set `I : Set ℕ`; instantiate `I` with an interval set for the source definition, where membership
  in `I` determines which endpoints count.

## References

* C. Dwork, N. Lynch and L. Stockmeyer,
  [*Consensus in the presence
  of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
  *Journal of the ACM* 35(2):288–323, 1988, Technical Remark 1 (p. 292) and §§2.1–2.3 (pp. 293–294).
-/

@[expose] public section

namespace Cslib.Distributed.TimedMessagePassing

/-- A step address: clock tick first, then its zero-based index within that tick's step list,
ordered lexicographically. The address of a send step also identifies that message occurrence.

Source: modeling convention for distinguishing message occurrences in the discrete-clock run model
of C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
abbrev Position := ℕ ×ₗ ℕ

/-- The clock tick of a step address, forgetting the within-tick index.

Source: projection onto the discrete real-time clock of C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
def Position.tick (x : Position) : ℕ := (ofLex x).1

/-- The clock tick of `toLex (t, i)` is `t`. -/
@[simp] theorem Position.tick_toLex (t i : ℕ) : Position.tick (toLex (t, i)) = t := rfl

/-- The two deterministic instructions of a local protocol. A `send` fixes the recipient, payload
and successor state; a `receive` fixes a transition function from the delivered multiset of
`(sender, payload)` pairs to the successor state.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, Technical Remark 1 (p. 292), §2.1 (p. 293), and §2.2
(p. 294, receivers know sender identity). -/
inductive Instruction (n : ℕ) (M S : Type*) where
  | send (recipient : Fin n) (payload : M) (next : S)
  | receive (next : Multiset (Fin n × M) → S)

/-- A deterministic local protocol for `n` processors with input values in `V`, payloads in `M` and
local states in `S`. Each processor's initial state is determined by its own input value, and its
next instruction depends on the processor and its current local state. Decision values and
irreversibility are not modeled separately.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
structure Protocol (n : ℕ) (V M S : Type*) where
  /-- Initialize a processor from its own input value. -/
  init : Fin n → V → S
  /-- The instruction determined by the processor and its current local state. -/
  instruction : Fin n → S → Instruction n M S

/-- The recorded action of a step: either a `send` specifying a recipient and payload, or a
`receive` carrying a raw finite set of step addresses (`Finset Position`). `Action` itself does
not constrain those addresses to be actual or pending sends; in a well-formed history
(`History.WellFormed`), every listed address is a pending send to the receiver.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293 (with raw `Position` addresses as a local
encoding). -/
inductive Action (n : ℕ) (M : Type*) where
  | send (recipient : Fin n) (payload : M)
  | receive (deliveries : Finset Position)

/-- One recorded processor step, storing the processor taking the step, its recorded `Action`,
and its recorded local state after the step.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
structure Step (n : ℕ) (M S : Type*) where
  /-- The processor taking this step. -/
  processor : Fin n
  /-- The recorded send or receive action. -/
  action : Action n M
  /-- The processor's recorded local state after this step. -/
  next : S

/-- Candidate infinite clock history for `n` processors on a complete network. A `History` stores
both the initial local-state assignment (`initial : Fin n → S`) before tick `0` and, for every
clock tick `t : ℕ`, the ordered finite list `steps t` of steps recorded at that tick (empty lists
represent idle ticks). `History` imposes no schedule legality, buffer rules or protocol
conformance; `History.WellFormed` enforces schedule and buffer legality, and `History.Conforms`
checks protocol conformance.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
structure History (n : ℕ) (M S : Type*) where
  /-- The local states of all processors before tick `0`. -/
  initial : Fin n → S
  /-- The ordered steps at each tick. Empty lists represent idle ticks. -/
  steps : ℕ → List (Step n M S)

namespace History

variable {n : ℕ} {V M S : Type*} (r : History n M S)

/-- Look up the step recorded at address `x`, namely index `(ofLex x).2` in `r.steps x.tick`;
returns `none` when the index is beyond the end of that tick's list. -/
def stepAt? (x : Position) : Option (Step n M S) := (r.steps x.tick)[(ofLex x).2]?

/-- If `r.stepAt? x` is a step whose action is `Action.send p m`, return
`some (s.processor, p, m)` (sender, recipient, payload); otherwise return `none`. -/
def sendAt? (x : Position) : Option (Fin n × Fin n × M) :=
  (r.stepAt? x).bind fun s ↦ match s.action with
    | .send p m => some (s.processor, p, m)
    | .receive _ => none

/-- If `r.stepAt? x` is a step whose action is `Action.receive ids`, return
`some (s.processor, ids)`, giving the receiving processor and its raw finite set of step
addresses (`Finset Position`); otherwise return `none`. `receiveAt?` does not check that the
addresses in `ids` are actual or pending sends; that legality is enforced by
`History.WellFormed`. -/
def receiveAt? (x : Position) : Option (Fin n × Finset Position) :=
  (r.stepAt? x).bind fun s ↦ match s.action with
    | .send _ _ => none
    | .receive ids => some (s.processor, ids)

/-- The receive recorded at `x` lists the address `sent` in its address set `ids`. On an arbitrary
history `sent` need not be a send address; in a well-formed history (`History.WellFormed`), this
means the send occurrence at `sent` is delivered to its intended receiver at `x`. -/
def DeliveredAt (sent x : Position) : Prop :=
  ∃ p ids, r.receiveAt? x = some (p, ids) ∧ sent ∈ ids

/-- The pending buffer of processor `p` just before position `x`: the set of step addresses
`sent < x` that are sends addressed to `p` and are not listed in any receive at an address
`y < x`. Buffers start empty and are derived from the history rather than stored separately.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
def pendingBefore (p : Fin n) (x : Position) : Set Position :=
  {sent | (∃ q m, r.sendAt? sent = some (q, p, m)) ∧ sent < x ∧
    ∀ y, y < x → ¬ r.DeliveredAt sent y}

/-- A legal timed message-passing run: at each tick `t`, every processor appears at most once in
`r.steps t` (`oncePerTick`), and at each receive address `x` by processor `p`, every address in
its recorded set `ids` lies in `r.pendingBefore p x` (`receivePending`). The receive condition
excludes nonexistent, future, misaddressed and previously delivered addresses, while allowing empty
receives. Does not require conformance to a protocol.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
structure WellFormed : Prop where
  /-- Each processor takes at most one step on a given tick. -/
  oncePerTick (t : ℕ) : ((r.steps t).map Step.processor).Nodup
  /-- The addresses consumed at a receive are pending sends for that receiver. -/
  receivePending (x : Position) (p : Fin n) (ids : Finset Position)
      (h : r.receiveAt? x = some (p, ids)) : (↑ids : Set Position) ⊆ r.pendingBefore p x

/-- In a well-formed history, a given address `sent` cannot satisfy `r.DeliveredAt sent x` at two
distinct positions `x` and `y`.

Source: immediate consequence of buffer removal in C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293 (derived here). -/
theorem WellFormed.delivery_unique {r : History n M S} (h : r.WellFormed)
    {sent x y : Position} (hx : r.DeliveredAt sent x) (hy : r.DeliveredAt sent y) : x = y := by
  rcases lt_trichotomy x y with hlt | heq | hgt
  · obtain ⟨p, ids, hrec, hmem⟩ := hy
    exact False.elim ((h.receivePending y p ids hrec hmem).2.2 x hlt hx)
  · exact heq
  · obtain ⟨p, ids, hrec, hmem⟩ := hx
    exact False.elim ((h.receivePending x p ids hrec hmem).2.2 y hgt hy)

/-- The protocol-visible multiset of `(sender, payload)` pairs extracted from a finite set of step
addresses `ids`. Each address in `ids` where `r.sendAt?` returns `some (q, _, m)` contributes
`(q, m)`, discarding the recipient and retaining multiplicity so distinct send addresses can
contribute the same `(sender, payload)` pair. Non-send addresses are omitted; in a well-formed
receive there are none. -/
def batch (ids : Finset Position) : Multiset (Fin n × M) :=
  ids.val.filterMap fun x ↦ (r.sendAt? x).map fun (q, _, m) ↦ (q, m)

/-- The local state of processor `p` just before tick `t`, computed recursively from `r.initial p`
at tick `0`. At tick `t + 1`, `stateBefore p (t + 1)` takes the recorded successor `s.next` of the
first step `s` by `p` in `r.steps t` (via `List.find?`), or keeps `stateBefore p t` when `p` does
not appear in `r.steps t`. On a well-formed history (`History.WellFormed`), `p` appears at most
once in each tick's list, so the step selected in `r.steps t` is `p`'s only step at tick `t`;
`stateBefore p t` is the state from which that step is taken and `stateBefore p (t + 1)` is its
recorded successor. -/
def stateBefore (p : Fin n) : ℕ → S
  | 0 => r.initial p
  | t + 1 => match (r.steps t).find? (fun s ↦ decide (s.processor = p)) with
    | none => stateBefore p t
    | some s => s.next

/-- Local protocol conformance for processor `p`, without assuming `History.WellFormed`. Checks
that `r.initial p = a.init p (input p)` and that every step `s` of `p` at address `x` matches
`a.instruction p (r.stateBefore p x.tick)`: a send step matches the prescribed recipient, payload
and successor state, and a receive step records successor state `next (r.batch ids)`. Because the
instruction is evaluated at the tick-start state `r.stateBefore p x.tick` (using the first matching
step of each earlier tick) rather than by sequential intra-tick replay, multiple steps by `p` in
the same tick on an ill-formed history are each checked against that tick-start state; under
`History.WellFormed`, `p` takes at most one step per tick and the two notions coincide. Schedule
and buffer legality are checked separately by `History.WellFormed`.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §§2.1–2.2, p. 293 (with tick-start lookup when
`WellFormed` is not assumed). -/
def Conforms (a : Protocol n V M S) (input : Fin n → V) (p : Fin n) : Prop :=
  r.initial p = a.init p (input p) ∧
    ∀ x s, r.stepAt? x = some s → s.processor = p →
      match a.instruction p (r.stateBefore p x.tick), s.action with
      | .send q m next, .send q' m' => q = q' ∧ m = m' ∧ s.next = next
      | .receive next, .receive ids => s.next = next (r.batch ids)
      | _, _ => False

/-- Processor `p` takes at least one step at tick `t` (i.e., appears in `r.steps t`). -/
def StepsAt (p : Fin n) (t : ℕ) : Prop := ∃ s ∈ r.steps t, s.processor = p

/-- Processor `p` is correct for protocol `a` and inputs `input` in an infinite clock history: it
satisfies `r.Conforms a input p` and takes a step at some tick `u ≥ t` for every `t : ℕ` (since
each tick list is finite, this means infinitely many steps). Does not assume `History.WellFormed`,
and does not define a separate finite-run correctness predicate.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.2, p. 293 (infinite-run case). -/
def Correct (a : Protocol n V M S) (input : Fin n → V) (p : Fin n) : Prop :=
  r.Conforms a input p ∧ ∀ t, ∃ u ≥ t, r.StepsAt p u

/-- An actual send occurrence at `sent` (with some sender `q`, recipient `p` and payload `m`) is
lost in an infinite clock history if `p` executes receives at arbitrarily late ticks (`∀ t, ∃ x
ids, t ≤ x.tick ∧ r.receiveAt? x = some (p, ids)`) yet `¬ r.DeliveredAt sent x` for every
position `x`. Merely remaining undelivered without arbitrarily late receives by `p` is
insufficient.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.1, p. 293. -/
def Lost (sent : Position) : Prop :=
  ∃ q p m, r.sendAt? sent = some (q, p, m) ∧
    (∀ t : ℕ, ∃ x ids, t ≤ x.tick ∧ r.receiveAt? x = some (p, ids)) ∧
    ∀ x, ¬ r.DeliveredAt sent x

/-- The positive communication bound `Δ` (`0 < Δ`) holds on a tick set `I : Set ℕ` when, for every
send at `sent` to `p` and receive at `x` by `p` with `sent.tick ∈ I`, `x.tick ∈ I` and
`sent.tick + Δ ≤ x.tick`, there is a position `y` with `y.tick ≤ x.tick` satisfying
`r.DeliveredAt sent y`. The threshold `sent.tick + Δ ≤ x.tick` is inclusive, and membership in `I`
determines which endpoints count. Delivery legality (including receiver identity and `sent < y`) is
supplied separately by `History.WellFormed`. There is no delivery deadline in the absence of a
qualifying receive in `I`, nor an obligation for a send outside `I`.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.3, p. 294. -/
def CommunicationBound (I : Set ℕ) (Δ : ℕ) : Prop :=
  0 < Δ ∧ ∀ sent x q p m ids,
    r.sendAt? sent = some (q, p, m) → r.receiveAt? x = some (p, ids) →
    sent.tick ∈ I → x.tick ∈ I → sent.tick + Δ ≤ x.tick →
    ∃ y, y.tick ≤ x.tick ∧ r.DeliveredAt sent y

/-- The positive processor bound `Φ` (`0 < Φ`) holds on a tick set `I : Set ℕ` for protocol `a`
and inputs `input` when, for every complete half-open window `Set.Ico t (t + Φ) ⊆ I` and every
processor `p` satisfying `r.Correct a input p`, there exists a tick `u ∈ Set.Ico t (t + Φ)` at
which `p` takes a step (`r.StepsAt p u`). The first tick `t` is included and `t + Φ` is excluded,
and different correct processors may step at different ticks in the window. If `I` contains no full
window of length `Φ` or no processor is correct, the scheduling condition holds vacuously.

Source: C. Dwork, N. Lynch and L. Stockmeyer,
[*Consensus in the presence
of partial synchrony*](https://groups.csail.mit.edu/tds/papers/Lynch/jacm88.pdf),
*Journal of the ACM* 35(2):288–323, 1988, §2.3, p. 294. -/
def ProcessorBound (a : Protocol n V M S) (input : Fin n → V) (I : Set ℕ) (Φ : ℕ) : Prop :=
  0 < Φ ∧ ∀ t, Set.Ico t (t + Φ) ⊆ I → ∀ p, r.Correct a input p →
    ∃ u ∈ Set.Ico t (t + Φ), r.StepsAt p u

end History
end Cslib.Distributed.TimedMessagePassing

end
