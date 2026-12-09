/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Foundations.Semantics.CacheCoherence

/-!
# MSI snooping maintains coherence

A finite execution of the baseline MSI snooping protocol for one block, over `n`
cores with private write-back caches on a bus, is a trace of bus transactions in
bus order. Transaction `j` moves boundary `j` to boundary `j + 1`; epoch `j`
contains the local hits between boundary `j` and transaction `j`. The final epoch
contains the hits after the last transaction. These intervals refine each core's
interval between its own bus transactions, preserving its program order.
Atomic requests and atomic transactions are modeled by discrete steps: a request
is ordered at its transaction index, and its effects complete at the next
boundary before another request for the block is ordered. A triggering miss
completes after its transaction and is listed with the next epoch's local hits.
Silent Shared evictions are folded into the following step boundary.

Local execution starts with each core's boundary cached copy. A load observes
that core's current copy; a store requires Modified permission and updates only
that copy. Snooped Modified holders supply their resulting cached data. Neither
local validity nor transaction validity assumes agreement with a global value.

Each epoch yields an `Epoch` snapshot: the logical start value is the Modified
holder's copy when one exists, else main memory; readable copies and write
permission come from the boundary states; the end value is the Modified holder's
resulting cached value. The wanted result gives `CoherentHistory`, exclusive
Modified ownership, and correctness of every load against the last preceding
store in logical time.
-/

@[expose] public section

namespace CSLibExt.CacheCoherence

/-- The stable states of one block: Modified is readable and writable, Shared
is read-only, and Invalid has no copy. -/
inductive MsiState : Type where
  | modified : MsiState
  | shared : MsiState
  | invalid : MsiState
deriving DecidableEq

/-- Read-shared, read-exclusive, and Modified writeback bus requests. -/
inductive MsiRequest : Type where
  | getS : MsiRequest
  | getM : MsiRequest
  | putM : MsiRequest
deriving DecidableEq

/-- A cache hit with its issuing core and observed or stored value. Miss
completions are listed with the next epoch's hits. -/
inductive LocalOp (n : ℕ) (Value : Type*) where
  | load : Fin n → Value → LocalOp n Value
  | store : Fin n → Value → LocalOp n Value

/-- A finite MSI execution for one block. Boundary `0` is initial; transaction
`j` follows `localOps j` and completes at boundary `j + 1`. `localOps length`
contains the final hits. Each hit list respects each core's program order.
Fields past their range carry no meaning. -/
structure MsiTrace (n : ℕ) (Value : Type*) where
  /-- The number of bus transactions. -/
  length : ℕ
  /-- Each core's stable state at each boundary. -/
  state : ℕ → Fin n → MsiState
  /-- Each core's boundary copy, absent when Invalid. -/
  cached : ℕ → Fin n → Option Value
  /-- The boundary main-memory value. -/
  mem : ℕ → Value
  /-- The core issuing each transaction. -/
  req : ℕ → Fin n
  /-- Each transaction's request kind. -/
  kind : ℕ → MsiRequest
  /-- The data transferred by each transaction. -/
  busData : ℕ → Value
  /-- Local hits in logical order in each epoch. -/
  localOps : ℕ → List (LocalOp n Value)

namespace MsiTrace

/-- Update a logical value by a store, leaving it unchanged by a load. -/
def applyOp {n : ℕ} {Value : Type*} (cur : Value) (op : LocalOp n Value) : Value :=
  match op with
  | .store _ v => v
  | .load _ _ => cur

/-- A store updates only its issuing core's copy; a load changes no copies. -/
def applyLocalOp {n : ℕ} {Value : Type*} (copies : Fin n → Option Value)
    (op : LocalOp n Value) : Fin n → Option Value :=
  match op with
  | .store c v => Function.update copies c (some v)
  | .load _ _ => copies

/-- Execute hits using private copies and fixed epoch permissions. Loads read
only the issuing core's current Shared or Modified copy. Stores require a
present Modified copy and update that core's copy before subsequent hits. -/
def LocalExec {n : ℕ} {Value : Type*} (state : Fin n → MsiState) :
    (Fin n → Option Value) → List (LocalOp n Value) → Prop
  | _, [] => True
  | copies, .load c v :: rest =>
    (state c = .shared ∨ state c = .modified) ∧ copies c = some v ∧
      LocalExec state copies rest
  | copies, .store c v :: rest =>
    state c = .modified ∧ (copies c).isSome = true ∧
      LocalExec state (applyLocalOp copies (.store c v)) rest

/-- The actual per-core copies after all local hits of epoch `j`. -/
def localEnd {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) :
    Fin n → Option Value :=
  (t.localOps j).foldl applyLocalOp (t.cached j)

/-- The boundary logical value: the Modified holder's copy if one exists, else
memory. Memory may be stale while a Modified copy exists. -/
noncomputable def epochStart {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (j : ℕ) : Value :=
  if h : ∃ c, t.state j c = .modified then
    (t.cached j (Classical.choose h)).getD (t.mem j)
  else t.mem j

/-- The Modified holder's resulting private copy, or memory if there is no
Modified holder. The default is irrelevant for valid traces with a holder. -/
noncomputable def epochEnd {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (j : ℕ) : Value :=
  if h : ∃ c, t.state j c = .modified then
    (t.localEnd j (Classical.choose h)).getD (t.mem j)
  else t.mem j

/-- Every load observes the running logical value, with stores replacing it.
This is an output property, separate from cache-local execution. -/
def ScansOk {n : ℕ} {Value : Type*} : List (LocalOp n Value) → Value → Prop
  | [], _ => True
  | .load _ v :: rest, cur => v = cur ∧ ScansOk rest cur
  | .store _ v :: rest, _ => ScansOk rest v

/-- All hits strictly before epoch `j`, earliest first. -/
def priorOps {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) :
    List (LocalOp n Value) :=
  (List.range j).flatMap fun i => t.localOps i

/-- The last preceding store's value, or `initial` if there is none. -/
def lastWriteBefore {n : ℕ} {Value : Type*} (t : MsiTrace n Value)
    (initial : Value) (j : ℕ) : Value :=
  (t.priorOps j).foldl applyOp initial

/-- Hits execute from the issuing cores' actual boundary copies. -/
def LocalValid {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) : Prop :=
  LocalExec (t.state j) (t.cached j) (t.localOps j)

/-- An atomic MSI transaction following the epoch's local hits. A Modified
holder supplies its resulting private copy, otherwise memory supplies the data.
GetS updates memory and downgrades a snooped Modified holder; GetM invalidates
other copies without updating memory; PutM writes back the requester's resulting
copy. Shared evictions at the boundary are silent. A Shared GetS requester has
silently evicted its copy before issuing its load miss. -/
def StepValid {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) : Prop :=
  let r := t.req j
  let copies := t.localEnd j
  let data := t.busData j
  ((∃ c, t.state j c = .modified) →
    ∃ c, t.state j c = .modified ∧ copies c = some data) ∧
  ((∀ c, t.state j c ≠ .modified) → data = t.mem j) ∧
  (t.kind j = .getS →
    (t.state j r = .invalid ∨ t.state j r = .shared) ∧
    t.state (j + 1) r = .shared ∧
    t.cached (j + 1) r = some data ∧
    t.mem (j + 1) = data ∧
    ∀ c, c ≠ r →
      (t.state j c = .modified →
        t.state (j + 1) c = .shared ∧ t.cached (j + 1) c = copies c) ∧
      (t.state j c = .shared →
        (t.state (j + 1) c = .shared ∧ t.cached (j + 1) c = copies c) ∨
        (t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
      (t.state j c = .invalid →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
  (t.kind j = .getM →
    (t.state j r = .invalid ∨ t.state j r = .shared) ∧
    t.state (j + 1) r = .modified ∧
    t.cached (j + 1) r = some data ∧
    t.mem (j + 1) = t.mem j ∧
    ∀ c, c ≠ r →
      (t.state j c = .invalid →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none) ∧
      ((t.state j c = .modified ∨ t.state j c = .shared) →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
  (t.kind j = .putM →
    t.state j r = .modified ∧
    copies r = some data ∧
    t.state (j + 1) r = .invalid ∧
    t.cached (j + 1) r = none ∧
    t.mem (j + 1) = data ∧
    ∀ c, c ≠ r →
      (t.state j c = .modified →
        t.state (j + 1) c = .modified ∧ t.cached (j + 1) c = copies c) ∧
      (t.state j c = .shared →
        (t.state (j + 1) c = .shared ∧ t.cached (j + 1) c = copies c) ∨
        (t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none)) ∧
      (t.state j c = .invalid →
        t.state (j + 1) c = .invalid ∧ t.cached (j + 1) c = none))

/-- A cold-start trace in the total bus order, with atomic MSI steps and
cache-local hits. Invalid means no copy at every boundary. -/
def Valid {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (initial : Value) : Prop :=
  t.mem 0 = initial ∧
  (∀ c, t.state 0 c = .invalid) ∧
  (∀ c, t.cached 0 c = none) ∧
  (∀ j, j ≤ t.length → ∀ c, t.cached j c = none ↔ t.state j c = .invalid) ∧
  (∀ j, j ≤ t.length → t.LocalValid j) ∧
  ∀ j, j < t.length → t.StepValid j

/-- Boundary permissions and copies, with the Modified holder's actual
resulting copy as the writer-enabled epoch's end value. -/
noncomputable def epochAt {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (j : ℕ) :
    Epoch n Value where
  startValue := t.epochStart j
  readValue := t.cached j
  canWrite c := decide (t.state j c = .modified)
  endWriteValue _ := t.epochEnd j

/-- Boundary snapshots in bus order, including the final epoch. -/
noncomputable def epochs {n : ℕ} {Value : Type*} (t : MsiTrace n Value) :
    List (Epoch n Value) :=
  (List.range (t.length + 1)).map t.epochAt

end MsiTrace

/-- **The MSI snooping protocol maintains coherence.** For one block and `n`
cores, a finite cold-start trace of totally ordered atomic bus transactions and
program-ordered local hits yields a `CoherentHistory`: single-writer-or-readers
permissions, start values carried from preceding writer-enabled epochs, and
readable copies matching the start. A Modified holder excludes all other valid
copies. Every load returns the last preceding store's value in logical time, or
`initial` before any store. Local execution reads each issuing core's current
cached copy and updates only its Modified copy on a store; snooped Modified
holders supply their resulting cached data. Global scan correctness is a
conclusion, not a condition on local execution. All caches initially are Invalid
and empty, with memory containing `initial`.

Source: D. J. Sorin, M. D. Hill and D. A. Wood, *A Primer on Memory Consistency
and Cache Coherence*, Synthesis Lectures on Computer Architecture, Morgan &
Claypool, 2011: §7.1 (snooping relies on a total order of coherence requests)
and §7.2 (the baseline MSI snooping protocol, Figure 7.2 with its transitions,
and the simple system model with atomic requests and atomic transactions of
§7.2.2). The assertion concerns logical boundaries and hits; physical-time
transient copies are outside this stable-state model. -/
public theorem_wanted msi_snooping_maintains_coherence
    {n : ℕ} {Value : Type*} (t : MsiTrace n Value) (initial : Value)
    (hvalid : t.Valid initial) :
    Epoch.CoherentHistory initial t.epochs ∧
      (∀ j, j ≤ t.length → ∀ w, t.state j w = .modified →
        ∀ c, c ≠ w → t.state j c = .invalid) ∧
      ∀ j, j ≤ t.length →
        MsiTrace.ScansOk (t.localOps j) (t.lastWriteBefore initial j)

end CSLibExt.CacheCoherence
