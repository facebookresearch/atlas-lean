/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Distributed.X86TSO.Axiomatic
public import CSLibExt.Foundations.Semantics.WeakMemory.X86TSOAbstractMachine

/-!
# Operational and axiomatic x86-TSO executions

Instruction semantics supplies candidate event structures, independently of the storage model.
Candidates with `n` events use `Fin n`; different branches may have different event counts and
read values. The equivalence below is pointwise on these candidates, so it applies to any finite
program producing them. The candidate family need not be finite: values may range over an
infinite type.

The storage machine is coupled to event issuance, processor-local registers, and the entry and
exit of LOCK'd instructions. A completed run issues every event once, releases the lock, and
drains every buffer. Outcomes record shared memory after draining and the final registers.
The axiomatic outcome uses the last memory write in memory order and the last register write in
program order, retaining initial values at unwritten locations. Both sides use the same total
initial valuation, embedded as a partial valuation by `some` on the axiomatic side.

## References

* S. Owens, S. Sarkar and P. Sewell, *A better x86 memory model: x86-TSO*, TPHOLs 2009,
  LNCS 5674, Springer, 391–407, Sections 3–4.
* S. Owens, S. Sarkar and P. Sewell, *A better x86 memory model: x86-TSO (extended version)*,
  UCAM-CL-TR-745, University of Cambridge, 2009, Appendices C–D.
* P. Sewell, S. Sarkar, S. Owens, F. Zappa Nardelli and M. O. Myreen,
  *x86-TSO: a rigorous and usable programmer's model for x86 multiprocessors*,
  Communications of the ACM 53(7):89–97, 2010.
-/

@[expose] public section

namespace Cslib.Distributed.X86TSO.Equivalence

open Cslib.Semantics.WeakMemory.X86TSO

/-- The events of one processor's instruction. -/
def instruction {E P A R V : Type*} (S : EventStructure E P A R V) (p : P) (i : ℕ) :
    Set E := {e | S.proc e = p ∧ S.poi e = i}

/-- Instruction and register consistency, separate from `ValidExecution`. Intra-instruction
causality is a strict partial order confined to one instruction. Registers belong to the acting
processor, conflicting register accesses are ordered, and each atomicity set is one complete
instruction containing a memory access. These are the event-structure conventions used for the
finite comparison. -/
structure WellFormed {E P A R V : Type*} (S : EventStructure E P A R V) : Prop where
  intra_irrefl : ∀ e, ¬ S.intraCausality e e
  intra_trans : ∀ e₁ e₂ e₃,
    S.intraCausality e₁ e₂ → S.intraCausality e₂ e₃ → S.intraCausality e₁ e₃
  intra_instruction : ∀ e₁ e₂, S.intraCausality e₁ e₂ →
    S.proc e₁ = S.proc e₂ ∧ S.poi e₁ = S.poi e₂
  register_local : ∀ e p r, (S.action e).loc = some (.reg p r) → S.proc e = p
  register_order : ∀ e₁ e₂ p r,
    (S.action e₁).loc = some (.reg p r) → (S.action e₂).loc = some (.reg p r) →
    ((∃ v, S.action e₁ = .write (.reg p r) v) ∨
      (∃ v, S.action e₂ = .write (.reg p r) v)) →
    e₁ = e₂ ∨ S.po e₁ e₂ ∨ S.po e₂ e₁
  atomic_instruction : ∀ es ∈ S.atomicity,
    (es ∩ S.memAccesses).Nonempty ∧ ∃ p i, es = instruction S p i

/-- Raw execution labels retain event identities; flushes and LOCK boundaries are administrative
steps and introduce no axiomatic events. -/
inductive RunLabel (E P : Type*) where
  | event (e : E)
  | flush (p : P)
  | acquire (p : P) (i : ℕ)
  | release (p : P) (i : ℕ)

/-- Storage, local registers, issued events, and the instruction currently holding the lock. -/
structure Configuration (E P A R V : Type*) where
  storage : State P A V
  registers : P → R → V
  issued : Set E
  active : Option (P × ℕ)

/-- Execute an event's action through the existing storage LTS or the local register file. -/
def actionStep {E P A R V : Type*} [DecidableEq P] [DecidableEq A] [DecidableEq R]
    (S : EventStructure E P A R V) (e : E) (c d : Configuration E P A R V) : Prop :=
  match S.action e with
  | .read (.mem a) v =>
    (abstractMachine P A V).Tr c.storage (.read (S.proc e) a v) d.storage ∧
      d.registers = c.registers
  | .write (.mem a) v =>
    (abstractMachine P A V).Tr c.storage (.write (S.proc e) a v) d.storage ∧
      d.registers = c.registers
  | .mfence =>
    (abstractMachine P A V).Tr c.storage (.mfence (S.proc e)) d.storage ∧
      d.registers = c.registers
  | .read (.reg p r) v =>
    d.storage = c.storage ∧ c.registers p r = v ∧ d.registers = c.registers
  | .write (.reg p r) v =>
    d.storage = c.storage ∧
      d.registers = Function.update c.registers p (Function.update (c.registers p) r v)

/-- Issue events in program order, with LOCK'd instructions bracketed by acquisition and release.
Every storage transition, including propagation and the lock guards, is taken by `abstractMachine`.
Other processors can still enqueue stores while the lock is held, as the storage rules permit. -/
def executionMachine {E P A R V : Type*} [DecidableEq P] [DecidableEq A] [DecidableEq R]
    (S : EventStructure E P A R V) : Cslib.LTS (Configuration E P A R V) (RunLabel E P) where
  Tr c label d := match label with
    | .event e =>
      e ∉ c.issued ∧ (∀ e', S.po e' e → e' ∈ c.issued) ∧
      (∀ es ∈ S.atomicity, e ∈ es → c.active = some (S.proc e, S.poi e)) ∧
      (∀ p i, c.active = some (p, i) → S.proc e = p → S.poi e = i) ∧
      actionStep S e c d ∧ d.issued = insert e c.issued ∧ d.active = c.active
    | .flush p =>
      (abstractMachine P A V).Tr c.storage (.flush p) d.storage ∧
      d.registers = c.registers ∧ d.issued = c.issued ∧ d.active = c.active
    | .acquire p i =>
      instruction S p i ∈ S.atomicity ∧ c.active = none ∧
      (∀ e ∈ instruction S p i, e ∉ c.issued) ∧
      (∀ e, S.proc e = p → S.poi e < i → e ∈ c.issued) ∧
      (abstractMachine P A V).Tr c.storage (.acquire p) d.storage ∧
      d.registers = c.registers ∧ d.issued = c.issued ∧ d.active = some (p, i)
    | .release p i =>
      c.active = some (p, i) ∧ (∀ e ∈ instruction S p i, e ∈ c.issued) ∧
      (abstractMachine P A V).Tr c.storage (.release p) d.storage ∧
      d.registers = c.registers ∧ d.issued = c.issued ∧ d.active = none

/-- Initial registers and memory, with no issued events, pending stores, or held lock. -/
def initialConfiguration {E P A R V : Type*} (initial : Location P A R → V) :
    Configuration E P A R V where
  storage := ⟨fun a => initial (.mem a), fun _ => [], none⟩
  registers := fun p r => initial (.reg p r)
  issued := ∅
  active := none

/-- A complete finite execution: all events have issued and all writes have propagated. -/
def OperationalExecution {E P A R V : Type*} [DecidableEq P] [DecidableEq A]
    [DecidableEq R] (S : EventStructure E P A R V) (initial : Location P A R → V)
    (trace : List (RunLabel E P)) (final : Configuration E P A R V) : Prop :=
  (executionMachine S).MTr (initialConfiguration initial) trace final ∧
    final.issued = Set.univ ∧ (∀ p, final.storage.buffers p = []) ∧
    final.storage.lockOwner = none ∧ final.active = none

/-- The complete memory and register observation of an operational configuration. -/
def observation {E P A R V : Type*} (c : Configuration E P A R V) : Location P A R → V
  | .mem a => c.storage.memory a
  | .reg p r => c.registers p r

/-- A witness uses the same initial valuation as the operational run. -/
def AxiomaticExecution {E P A R V : Type*} (S : EventStructure E P A R V)
    (initial : Location P A R → V) (X : ExecutionWitness E P A R V) : Prop :=
  X.initialState = (fun l => some (initial l)) ∧ ValidExecution S X

/-- The final value at each location comes from its last write, or from the initial valuation
when there is no write. Memory writes use memory order; register writes use program order. -/
def AxiomaticObservation {E P A R V : Type*} (S : EventStructure E P A R V)
    (X : ExecutionWitness E P A R V) (outcome : Location P A R → V) : Prop :=
  ∀ l,
    ((∀ e v, S.action e ≠ .write l v) ∧ X.initialState l = some (outcome l)) ∨
    ∃ w, S.action w = .write l (outcome l) ∧
      ∀ w' v, S.action w' = .write l v →
        w' = w ∨ match l with
          | .mem _ => X.mo w' w
          | .reg _ _ => S.po w' w

/-- Instruction semantics describes a program's candidates, allowing each finite event count.
It fixes actions, values, instruction indices, causality and atomicity before either memory
model is consulted. -/
abbrev ProgramCandidates (P A R V : Type*) :=
  (n : ℕ) → Set (EventStructure (Fin n) P A R V)

/-- Final outcomes accepted by some candidate of a program coupled to the storage machine. -/
def operationalOutcomes {P A R V : Type*} [DecidableEq P] [DecidableEq A] [DecidableEq R]
    (program : ProgramCandidates P A R V) (initial : Location P A R → V) :
    Set (Location P A R → V) :=
  {outcome | ∃ n, ∃ S ∈ program n, ∃ trace final,
    OperationalExecution S initial trace final ∧ observation final = outcome}

/-- Final outcomes accepted by some candidate with an existing axiomatic validity witness. -/
def axiomaticOutcomes {P A R V : Type*} (program : ProgramCandidates P A R V)
    (initial : Location P A R → V) : Set (Location P A R → V) :=
  {outcome | ∃ n, ∃ S ∈ program n, ∃ X,
    AxiomaticExecution S initial X ∧ AxiomaticObservation S X outcome}

/-- **Equivalence of operational and axiomatic x86-TSO.** For every program's finite candidate
executions on finitely many processors, an event structure can be executed by the store-buffer
machine exactly when it has a valid axiomatic witness. The two models also allow exactly the
same final memory and register outcomes. The correspondence preserves the event structure,
including read values, instruction order and LOCK sets, while administrative steps are hidden.

Instruction consistency is an explicit hypothesis because `ValidExecution` does not include
it. Initial valuations are total on both memory and registers; the axiomatic partial map is
fixed to their `some` embedding. Final outcomes are observed after buffers drain and LOCK'd
instructions finish. The candidate family represents the program's instruction semantics and
contains only finite event structures, without requiring finitely many possible read values.

This is the finite execution form of the equivalence proved in HOL4 by Owens, Sarkar and Sewell,
*A better x86 memory model: x86-TSO* (TPHOLs 2009, Sections 3–4; extended version, Appendices C–D),
also described by Sewell et al., *x86-TSO: a rigorous and usable programmer's model for x86
multiprocessors* (Communications of the ACM, 2010). -/
theorem_wanted operational_axiomatic_equivalence {P A R V : Type*} [Finite P]
    [DecidableEq P] [DecidableEq A] [DecidableEq R]
    (program : ProgramCandidates P A R V)
    (hprogram : ∀ n, ∀ S ∈ program n, WellFormed S)
    (initial : Location P A R → V) :
    (∀ n, ∀ S ∈ program n,
      (∃ trace final, OperationalExecution S initial trace final) ↔
        ∃ X, AxiomaticExecution S initial X) ∧
    operationalOutcomes program initial = axiomaticOutcomes program initial

end Cslib.Distributed.X86TSO.Equivalence
