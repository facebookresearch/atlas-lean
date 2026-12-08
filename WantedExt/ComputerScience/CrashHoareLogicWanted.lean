/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Logics.Hoare.AsyncDisk

/-!
# Crash Hoare logic over the asynchronous disk model

Commands are modeled by their executions over disks: each execution starts from a disk
and either terminates in a final disk or crashes, recording the disk at the crash point
and the post-crash disk. Every crash outcome follows the reused asynchronous disk model.
`Logic` states validity of crash triples `{P} c {Q} {C}` and of recovery specifications,
constructed by `crashHoareLogic`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Hoare.CrashHoareLogicWanted

open Cslib.Hoare.AsyncDisk (Disk model)

/-- How one execution of a command over disks ends: it either terminates in a final disk,
or it crashes, recording both the disk at the crash point and the post-crash disk. -/
inductive Outcome (size : ℕ) (Value : Type*) where
  | terminated (final : Disk size Value)
  | crashed (atCrash postCrash : Disk size Value)

/-- An execution of a command: the disk it starts from and how it ends. -/
structure Execution (size : ℕ) (Value : Type*) where
  start : Disk size Value
  outcome : Outcome size Value

/-- A command over the crash disk model: the set of its executions. Every recorded crash
outcome is a legal crash-model outcome of the disk at the crash point, so crashes follow
the reused asynchronous disk model. -/
structure Command (size : ℕ) (Value : Type*) where
  executions : Set (Execution size Value)
  crashLaw : ∀ e ∈ executions, ∀ atCrash postCrash : Disk size Value,
    e.outcome = .crashed atCrash postCrash → (model size Value).crash atCrash postCrash

/-- `Restarts r s d'` holds when running the recovery command `r` from disk `s` ends by
terminating in `d'` after crashing and being restarted after reboot any number of times:
either `r` terminates directly, or one of its executions crashes and the restart chain
continues from the post-crash disk. Only `r` runs here; the main command is never rerun. -/
inductive Restarts {size : ℕ} {Value : Type*} (r : Command size Value) :
    Disk size Value → Disk size Value → Prop where
  | done {s d' : Disk size Value} (e : Execution size Value) :
      e ∈ r.executions → e.start = s → e.outcome = .terminated d' → Restarts r s d'
  | crash {s d' : Disk size Value} (e : Execution size Value)
      (atCrash postCrash : Disk size Value) :
      e ∈ r.executions → e.start = s → e.outcome = .crashed atCrash postCrash →
      Restarts r postCrash d' → Restarts r s d'

/-- Crash Hoare logic over the asynchronous disk model: validity of crash triples
`{P} c {Q} {C}` and of recovery specifications, each pinned to its defining clause. -/
structure Logic (size : ℕ) (Value : Type*) where
  triple : Set (Disk size Value) → Command size Value →
    Set (Disk size Value) → Set (Disk size Value) → Prop
  triple_iff : ∀ (P : Set (Disk size Value)) (c : Command size Value)
    (Q C : Set (Disk size Value)),
    triple P c Q C ↔
      ∀ e ∈ c.executions, e.start ∈ P →
        (∃ d' : Disk size Value, e.outcome = .terminated d' ∧ d' ∈ Q) ∨
          ∃ atCrash postCrash : Disk size Value,
            e.outcome = .crashed atCrash postCrash ∧ atCrash ∈ C
  recovery : Set (Disk size Value) → Command size Value → Command size Value →
    (Bool → Set (Disk size Value)) → Prop
  recovery_iff : ∀ (P : Set (Disk size Value)) (c r : Command size Value)
    (Q : Bool → Set (Disk size Value)),
    recovery P c r Q ↔
      ∀ e ∈ c.executions, e.start ∈ P →
        (∃ d' : Disk size Value, e.outcome = .terminated d' ∧ d' ∈ Q false) ∨
          ∃ atCrash postCrash : Disk size Value,
            e.outcome = .crashed atCrash postCrash ∧
              ∀ d' : Disk size Value, Restarts r postCrash d' → d' ∈ Q true

/-- **Crash Hoare logic over the asynchronous disk model.** The wanted data is the logic
`Logic size Value`: validity of crash triples `{P} c {Q} {C}` (`Logic.triple`, pinned by
`Logic.triple_iff`: every execution of `c` from `P` either terminates in `Q` or crashes in a disk in
`C` at the crash point, while each post-crash disk follows the model's crash relation
(`Command.crashLaw`)) and validity of recovery specifications `{P} c ≫ r {Q}` (`Logic.recovery`,
pinned by `Logic.recovery_iff`: every execution of `c` from `P` either terminates in a disk in
`Q false`, or crashes, and then every run of `r` from the post-crash disk that terminates, after
crashing and restarting any number of times per `Restarts`, ends in a disk in `Q true`; the flag
says whether the run completed or recovered, the source's `ret`; `c` is never rerun). States are
disks of the reused `Cslib.Hoare.AsyncDisk.model`, and every crash outcome follows that model's
crash relation (`Command.crashLaw`). Recovery validity is partial: it constrains the executions in
which `r` eventually terminates.

Source: H. Chen, D. Ziegler, T. Chajed, A. Chlipala, M. F. Kaashoek and N. Zeldovich,
"Using Crash Hoare logic for certifying the FSCQ file system", SOSP 2015, Section 3. -/
def_wanted crashHoareLogic (size : ℕ) (Value : Type*) : Logic size Value

end Cslib.Hoare.CrashHoareLogicWanted
