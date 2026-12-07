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

/-!
# Polling driver simulation of the sampled register

Sources: H. Kopetz, *Real-Time Systems: Design Principles for Distributed Embedded Applications*,
2nd ed., Springer, 2011, Chapter 4; N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann,
1996, Chapter 8.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Semantics.Peripheral.PollingDriverSimulation

open Cslib.Semantics.Peripheral.OverwriteSampleRegister
open Cslib.Distributed.OverwriteNewestRegister (Operation publications run)

/-- The driver's only local data are its phase and, in `got`, the pair awaiting emission. -/
inductive Phase (α : Type*) where
  | idle
  | polled
  | got (number : ℕ) (value : α)

/-- The composed state. `count` is an environment ghost counter, counting publications alone. -/
structure State (α : Type*) where
  phase : Phase α
  slot : Slot α
  count : ℕ

/-- Publications may interleave with every driver action; reads record their atomic result. -/
inductive DriverLabel (α : Type*) where
  | publish (number : ℕ) (value : α)
  | poll
  | read (result : Slot α)
  | emit (number : ℕ) (value : α)
  | internal

/-- Sequentially consistent composition with a publishing environment. Ready observes the slot
without reserving it. Internal actions preserve the entire driver view and register state. -/
inductive DriverStep {α : Type*} : State α → DriverLabel α → State α → Prop where
  | publish (p : Phase α) (s : Slot α) (c : ℕ) (v : α) :
      DriverStep ⟨p, s, c⟩ (.publish (c + 1) v) ⟨p, some (c + 1, v), c + 1⟩
  | poll (s : Slot α) (c : ℕ) :
      DriverStep ⟨.idle, s, c⟩ .poll ⟨if s.isSome then .polled else .idle, s, c⟩
  | read (s : Slot α) (c : ℕ) :
      DriverStep ⟨.polled, s, c⟩ (.read s)
        ⟨match s with | none => .idle | some (n, v) => .got n v, none, c⟩
  | emit (n : ℕ) (v : α) (s : Slot α) (c : ℕ) :
      DriverStep ⟨.got n v, s, c⟩ (.emit n v) ⟨.idle, s, c⟩
  | internal (x : State α) : DriverStep x .internal x

/-- The driver, register, and publishing environment as a labelled transition system. -/
def driverLTS (α : Type*) : Cslib.LTS (State α) (DriverLabel α) where
  Tr := DriverStep

/-- Retain exactly the atomic register operations. -/
def registerLabel? {α : Type*} : DriverLabel α → Option (Label α)
  | .publish n v => some (.publish n v)
  | .read r => some (.read r)
  | _ => none

/-- Forget publication numbers and read results to obtain the prerequisite's input history. -/
def operation? {α : Type*} : DriverLabel α → Option (Operation α)
  | .publish _ v => some (.publish v)
  | .read _ => some .read
  | _ => none

/-- Publication numbers emitted by the driver, in occurrence order. -/
def emittedIds {α : Type*} (events : List (DriverLabel α)) : List ℕ :=
  events.filterMap fun
    | .emit n _ => some n
    | _ => none

/-- **A polling driver simulates the sampled-register specification.** Erasing the local phase
and environment ghost counter matches publications and atomic reads with one register step, and
polls, emits and internal actions with zero steps. Every finite composed run therefore projects
to a register trace. Starting idle with an empty slot and counter zero, the projected history is
exactly `OverwriteNewestRegister.run` on its unnumbered operations. Each emit has an earlier read
returning its exact pair, and distinct emits use distinct read occurrences. Emitted numbers
strictly increase and emitted values equal their one-based numbered publications.

The counter implements the prerequisite's consecutive, one-based publication numbering; it is
not driver data. Register read ordering and value fidelity are supplied by the proved
`Cslib.Distributed.OverwriteNewestRegister.trace_correct`, not assumed as hypotheses. Polling is
an observation, so a publication between poll and read may replace the observed sample. The
claims concern finite runs and thus every finite prefix of an infinite execution.

Sources: H. Kopetz, *Real-Time Systems*, 2nd ed., Springer, 2011, Chapter 4 (state messages);
N. A. Lynch, *Distributed Algorithms*, Morgan Kaufmann, 1996, Chapter 8 (traces and simulations). -/
theorem_wanted pollingDriver_correct (α : Type*) :
    (∀ (x y : State α) (μ : DriverLabel α), (driverLTS α).Tr x μ y →
      match registerLabel? μ with
      | some label => (registerLTS α).Tr x.slot label y.slot
      | none => y.slot = x.slot) ∧
    (∀ (x y : State α) (events : List (DriverLabel α)),
      (driverLTS α).MTr x events y →
      (registerLTS α).MTr x.slot (events.filterMap registerLabel?) y.slot) ∧
    (∀ (events : List (DriverLabel α)) (final : State α),
      (driverLTS α).MTr ⟨.idle, none, 0⟩ events final →
      (events.filterMap registerLabel?, final.slot) = run (events.filterMap operation?) ∧
      (∃ f : ℕ → ℕ,
        (∀ (i n : ℕ) (v : α), events[i]? = some (.emit n v) →
          f i < i ∧ events[f i]? = some (.read (some (n, v)))) ∧
        (∀ (i₁ i₂ n₁ n₂ : ℕ) (v₁ v₂ : α),
          events[i₁]? = some (.emit n₁ v₁) → events[i₂]? = some (.emit n₂ v₂) →
          f i₁ = f i₂ → i₁ = i₂)) ∧
      (emittedIds events).Pairwise (· < ·) ∧
      (∀ (i n : ℕ) (v : α), events[i]? = some (.emit n v) →
        0 < n ∧ (publications (events.filterMap operation?))[n - 1]? = some v))

end Cslib.Semantics.Peripheral.PollingDriverSimulation
