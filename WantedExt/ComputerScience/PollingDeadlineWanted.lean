/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.OverwriteNewestRegister
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Defs

@[expose] public section

set_option autoImplicit false

namespace Cslib.Distributed.OverwriteNewestRegister

open Cslib.Semantics.Peripheral.OverwriteSampleRegister

/-- Publication numbers and values returned by successful reads, in trace order. -/
def successfulReadPublications {α : Type*} (events : List (Label α)) : List (ℕ × α) :=
  events.filterMap fun
    | .read result => result
    | .publish _ _ => none

/-- **A polling deadline ensures every sample is read before the next.** In a finite history
of the initially empty, atomic, destructive-read register, all reads belong to one driver.
Publication numbers are one-based: publication `n` has value at index `n - 1` and acquisition
and publication time `t n`. Consecutive publications are separated by at least `Tmin > 0`.
The clock has positive frequency `fclk`; the four cycle budgets are nonnegative natural numbers.

The ready check for a publication observes the computed slot after `checkCut i` operations,
with its time between the adjacent operation times. Polling takes at most `Cpoll` cycles,
plus the portions `irqPoll i` and `busPoll i` of the interrupt and bus budgets. If the check
sees a nonempty slot, dispatch through atomic read completion takes at most `Cread` cycles
plus the remaining portions of those budgets. Thus there is no uncharged delay between a
positive check and starting its read; interrupt and bus delays may occur in either phase.
Ready checks do not change the register. Empty checks need not trigger reads.

The history includes the required checks and bounded read completions even for its last
publication; arbitrary prefixes ending before a deadline are not complete histories here.
If the total budget divided by `fclk` is less than `Tmin`, each publication is returned within
that budget and before the next publication. Every publication finds the slot empty, so none
is overwritten unread. The successful reads have exactly the publication numbers and values
in order, and pairing each returned number with `t` gives the acquisition-time sample sequence.
The register semantics and publication numbering are those of `trace_correct`.

Source: ATLAS, *A polling deadline ensures every sample is read before the next*;
H. Kopetz, *Real-Time Systems: Design Principles for Distributed Embedded Applications*,
2nd ed., Springer, 2011, Chapter 4; N. A. Lynch, *Distributed Algorithms*,
Morgan Kaufmann, 1996, Chapter 8. -/
theorem_wanted polling_deadline_reads_every_publication {α Reader : Type*}
    (ops : List (Operation α)) (time t : ℕ → ℝ) (reader : ℕ → Reader) (driver : Reader)
    (checkCut : ℕ → ℕ) (checkTime irqPoll busPoll : ℕ → ℝ)
    (Cpoll Cread Cirq Cbus : ℕ) (fclk Tmin : ℝ)
    (hclock : 0 < fclk) (hperiod : 0 < Tmin) (htime : Monotone time)
    (hsole : ∀ i, ops[i]? = some .read → reader i = driver)
    (hpublicationTime : ∀ i n v, (run ops).1[i]? = some (.publish n v) → time i = t n)
    (hspacing : ∀ n, 0 < n → n < (publications ops).length → Tmin ≤ t (n + 1) - t n)
    (hirq : ∀ i, 0 ≤ irqPoll i ∧ irqPoll i ≤ (Cirq : ℝ))
    (hbus : ∀ i, 0 ≤ busPoll i ∧ busPoll i ≤ (Cbus : ℝ))
    (hpoll : ∀ i n v, (run ops).1[i]? = some (.publish n v) →
      i < checkCut i ∧ checkCut i ≤ ops.length ∧
        time (checkCut i - 1) ≤ checkTime i ∧
        (checkCut i < ops.length → checkTime i ≤ time (checkCut i)) ∧
        checkTime i - time i ≤ ((Cpoll : ℝ) + irqPoll i + busPoll i) / fclk)
    (hread : ∀ i n v, (run ops).1[i]? = some (.publish n v) →
      (run (ops.take (checkCut i))).2 ≠ none →
      ∃ j, checkCut i ≤ j ∧ j < ops.length ∧ ops[j]? = some .read ∧
        time j - checkTime i ≤
          ((Cread : ℝ) + ((Cirq : ℝ) - irqPoll i) + ((Cbus : ℝ) - busPoll i)) / fclk)
    (hdeadline : ((Cpoll : ℝ) + Cread + Cirq + Cbus) / fclk < Tmin) :
    (∀ i n v, (run ops).1[i]? = some (.publish n v) →
      ∃ j, i < j ∧ (run ops).1[j]? = some (.read (some (n, v))) ∧
        time j ≤ t n + ((Cpoll : ℝ) + Cread + Cirq + Cbus) / fclk ∧
        time j < t n + Tmin ∧
        (n < (publications ops).length → time j < t (n + 1))) ∧
      (∀ i n v, (run ops).1[i]? = some (.publish n v) → (run (ops.take i)).2 = none) ∧
      successfulReadPublications (run ops).1 =
        (publications ops).zipIdx.map (fun (v, k) => (k + 1, v)) ∧
      (successfulReadPublications (run ops).1).map (fun (n, v) => (n, v, t n)) =
        (publications ops).zipIdx.map (fun (v, k) => (k + 1, v, t (k + 1)))

end Cslib.Distributed.OverwriteNewestRegister
