/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.Peripheral.OverwriteSampleRegister
public import CSLibExt.Computability.Distributed.OverwriteNewestRegister

set_option autoImplicit false

@[expose] public section

namespace Cslib.Distributed.OverwriteNewestRegister

open Cslib.Semantics.Peripheral.OverwriteSampleRegister

/-- The `Ready` event reports nonemptiness and preserves the register state. -/
def ready {α : Type*} (slot : Slot α) : Bool × Slot α :=
  (slot.isSome, slot)

/-- Observations and final state of one driver attempt. `reads` contains only the driver's read;
`none` is retained in its read event, but is excluded from delivered samples. -/
structure ReadyReadAttempt (α : Type*) where
  nonempty : Bool
  reads : List (Label α)
  samples : List (Slot α)
  slot : Slot α

/-- Run `before` from the empty register, check readiness, allow `between` to interleave, then
perform one atomic read if readiness was positive. Both histories contain publications and reads
by other readers; their lengths and values are unrestricted. -/
def readyRead {α : Type*} (before between : List (Operation α)) : ReadyReadAttempt α :=
  let checked := ready (run before).2
  let middle := run.go (publications before).length checked.2 between
  if checked.1 then
    let reading := run.go ((publications before).length + (publications between).length)
      middle.2 [.read]
    { nonempty := checked.1
      reads := reading.1
      samples := reading.1.filterMap fun
        | .read (some sample) => some (some sample)
        | _ => none
      slot := reading.2 }
  else
    { nonempty := checked.1, reads := [], samples := [], slot := middle.2 }

/-- **A ready check followed by an optional read never delivers an empty sample.** For every
finite history `before`, starting from the empty overwrite-newest register, and every finite
interleaving `between` of publications and other readers' reads, `Ready` reports nonemptiness
without changing the state. A positive report triggers one atomic optional read, which returns
its current slot and empties it; a negative report triggers no read or delivery. An empty read
produces no sample, while a returned pair is delivered unchanged. Every delivered pair has a
positive one-based publication number and the actual value of that publication. Readiness does
not reserve the slot: an intervening reader can empty it, and an intervening publication can
replace it. This extends the provenance guarantee of `trace_correct`.

Source: ATLAS, *A ready check followed by an optional read never delivers an empty sample*;
H. Kopetz, *Real-Time Systems: Design Principles for Distributed Embedded Applications*,
2nd ed., Springer, 2011, Chapter 4; N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann,
1996, Chapter 8. Finite histories represent the prefix ending at a particular driver attempt;
no bound on the number of intervening events or assumption of read success is imposed. -/
theorem_wanted readyRead_correct {α : Type*} (before between : List (Operation α)) :
    let attempt := readyRead before between
    let current := (run (before ++ between)).2
    (∀ slot : Slot α, ready slot = (slot.isSome, slot)) ∧
      attempt.nonempty = (run before).2.isSome ∧
      attempt.reads = (if attempt.nonempty then [Label.read current] else []) ∧
      attempt.samples = (if attempt.nonempty then current.toList.map some else []) ∧
      (attempt.nonempty = true → attempt.slot = none) ∧
      none ∉ attempt.samples ∧
      ∀ (n : ℕ) (v : α), some (n, v) ∈ attempt.samples →
        0 < n ∧ (publications (before ++ between))[n - 1]? = some v

end Cslib.Distributed.OverwriteNewestRegister
