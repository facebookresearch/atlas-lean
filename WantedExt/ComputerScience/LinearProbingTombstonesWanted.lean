/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.OpenAddressing
public import Mathlib.Basic.Real.Basic

/-!
# Linear probing with tombstones and periodic rebuilding
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.LinearProbingTombstones

universe u

inductive Slot (K : Type u) where
  | free
  | key (value : K)
  | tombstone
  deriving DecidableEq

abbrev Table (K : Type u) (n : Nat) := Vector (Slot K) n

def liveKeys {K : Type u} {n : Nat} (table : Table K n) : List K :=
  table.toList.filterMap fun slot => match slot with
    | .key key => some key
    | _ => none

def empty (K : Type u) (n : Nat) : Table K n :=
  Vector.replicate n .free

/-- Unique keys, each reachable before a free slot in its circular probe sequence. -/
def Valid {K : Type u} {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) : Prop :=
  (liveKeys table).Nodup ∧
    ∀ (j : Fin n) (key : K), table.get j = .key key →
      ∃ i < n, OpenAddressing.linearProbe hash n hn key i = j ∧
        ∀ e < i, table.get (OpenAddressing.linearProbe hash n hn key e) ≠ .free

def probeSlots {K : Type u} {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (key : K) : List (Fin n) :=
  (List.range n).map (OpenAddressing.linearProbe hash n hn key)

/-- Query `key`: scan its probe sequence in circular order from `hash key`, skipping
tombstones and slots holding other keys. Return the matching slot's index on a hit, and `none`
at the first free slot or after scanning all `n` slots. -/
def query {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) (key : K) : Option (Fin n) :=
  ((probeSlots hash hn key).find? fun j =>
    decide (table.get j = .free ∨ table.get j = .key key)).bind fun j =>
      if table.get j = .key key then some j else none

def erase {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) (key : K) : Table K n :=
  match query hash hn table key with
  | none => table
  | some j => table.set j.val .tombstone j.isLt

/-- Insert `key`: return `none` if `key` is already live. Otherwise write it into the first
free or tombstone slot of its probe sequence and return the updated table, or return `none` if
no such slot exists. The caller's input table is not modified. -/
def insert {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (table : Table K n) (key : K) : Option (Table K n) :=
  if key ∈ liveKeys table then none else
    ((probeSlots hash hn key).find? fun j =>
      decide (table.get j = .free ∨ table.get j = .tombstone)).map fun j =>
        table.set j.val (.key key) j.isLt

/-- `after` is a rebuild of `before` when some duplicate-free order of exactly the live keys of
`before`, inserted one by one into the empty table, produces `after`, and `after` has the same
live keys as `before`, no tombstones, and is valid. -/
def Rebuilt {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (before after : Table K n) : Prop :=
  ∃ order : List K, order.Nodup ∧
    (∀ key : K, key ∈ order ↔ key ∈ liveKeys before) ∧
    order.foldlM (insert hash hn) (empty K n) = some after ∧
    (∀ key : K, key ∈ liveKeys after ↔ key ∈ liveKeys before) ∧
    (∀ j : Fin n, after.get j ≠ .tombstone) ∧ Valid hash hn after

structure State (K : Type u) (n : Nat) where
  table : Table K n
  insertions : Nat

inductive Call (K : Type u) where
  | insert (key : K)
  | erase (key : K)
  deriving DecidableEq

/-- One transition with insertion period `R`, where the counter records successful insertions
since the last rebuild. A state whose counter is already at least `R` is rejected. A successful
insertion increments the counter and, on reaching `R`, rebuilds the table with `rebuild` and
resets the counter to `0`. Deleting a present key writes a tombstone and leaves the counter
unchanged. Rejected calls (inserting a live key, a full probe sequence, deleting an absent key)
have no next state. -/
def periodicStep {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat)
    (hn : 0 < n) (R : Nat) (rebuild : Table K n → Table K n)
    (state : State K n) (call : Call K) : Option (State K n) :=
  if state.insertions < R then
    match call with
    | .insert key =>
        (insert hash hn state.table key).map fun table =>
          if state.insertions + 1 = R then ⟨rebuild table, 0⟩
          else ⟨table, state.insertions + 1⟩
    | .erase key =>
        if key ∈ liveKeys state.table then
          some ⟨erase hash hn state.table key, state.insertions⟩
        else none
  else none

/-- `step` implements the model with period `R` when one rebuilding routine `rebuild` both
satisfies `Rebuilt` on every valid table and yields `step = periodicStep hash hn R rebuild`. -/
def Implements {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (R : Nat) (step : State K n → Call K → Option (State K n)) : Prop :=
  ∃ rebuild : Table K n → Table K n,
    (∀ table : Table K n, Valid hash hn table → Rebuilt hash hn table (rebuild table)) ∧
    step = periodicStep hash hn R rebuild

/-- A table is at load `x` when `x ≥ 1` and its number of live keys equals `(1 - 1/x) n`
exactly, without rounding. -/
def AtLoad {K : Type u} {n : Nat} (x : ℝ) (table : Table K n) : Prop :=
  1 ≤ x ∧ ((liveKeys table).length : ℝ) = (1 - 1 / x) * (n : ℝ)

/-- `ClassicalPeriod n R x` holds when `n > 0`, `x ≥ 1`, `R > 0` and `R = n / (2x)` exactly. It
recognizes that exact equality; it does not force an implementation to select this period. -/
def ClassicalPeriod (n R : Nat) (x : ℝ) : Prop :=
  0 < n ∧ 1 ≤ x ∧ 0 < R ∧ (R : ℝ) = (n : ℝ) / (2 * x)

/-- A trace `states`, `calls` hovers at load `x` when `step` implements the model with period
`R`, every state is valid with counter below `R`, every call succeeds into the next state, and
every even state is at load `x` exactly. The calls alternate insert, erase throughout, or erase,
insert throughout. -/
def Hovers {K : Type u} [DecidableEq K] {n : Nat} (hash : K → Nat) (hn : 0 < n)
    (R : Nat) (step : State K n → Call K → Option (State K n)) (x : ℝ)
    (states : Nat → State K n) (calls : Nat → Call K) : Prop :=
  Implements hash hn R step ∧
    (∀ t : Nat, Valid hash hn (states t).table ∧ (states t).insertions < R) ∧
    (∀ t : Nat, step (states t) (calls t) = some (states (t + 1))) ∧
    (∀ t : Nat, AtLoad x (states (2 * t)).table) ∧
    ((∀ t : Nat, ∃ a b : K,
        calls (2 * t) = .insert a ∧ calls (2 * t + 1) = .erase b) ∨
      (∀ t : Nat, ∃ a b : K,
        calls (2 * t) = .erase a ∧ calls (2 * t + 1) = .insert b))

structure Model (K : Type u) (n : Nat) where
  step : State K n → Call K → Option (State K n)
  classicalPeriod : ℝ → Prop
  hovers : ℝ → (Nat → State K n) → (Nat → Call K) → Prop

/-- **Linear probing with tombstones and periodic rebuilding.** For a positive capacity `n`,
keys with decidable equality, a hash function, and a positive insertion period `R`, supply a
model whose transition function uses `query`, `insert`, and `erase`, with a rebuilding function
satisfying `Rebuilt` on every valid table. Queries stop at a matching key or a free slot and skip
other keys and tombstones. Deletion writes a tombstone; insertion writes the first free or
tombstone slot. `periodicStep` rebuilds immediately after each `R` successful insertions,
reinserting all live keys into a free table in an unspecified order.

The finite-table conventions are a scan of at most `n` slots, fresh-key insertions, deletion
of present keys, and an insertion counter initially zero after a rebuild. Failed operations
return no next state. Validity requires unique, probe-reachable keys; no finiteness assumption
on the key universe is needed. `ClassicalPeriod n R x` expresses `R = n / (2x)` exactly, with
no rounding convention. `Hovers hash hn R step x states calls` permits either alternating
phase, with exactly `(1 - 1/x)n` keys at the even states. These exact equalities restrict the
parameters to integral populations and periods. The model's period and hovering predicates are
required to coincide with these definitions; existence of a hovering workload is not asserted.
No expected-time bound is asserted.

Sources: Michael A. Bender, Bradley C. Kuszmaul, and William Kuszmaul,
*Linear Probing Revisited: Tombstones Mark the Demise of Primary Clustering*, FOCS 2021,
arXiv:2107.01250; Donald E. Knuth, *The Art of Computer Programming*, Volume 3:
*Sorting and Searching*, second edition, Addison-Wesley, 1998.
-/
def_wanted linear_probing_with_tombstones {K : Type u} [DecidableEq K] (n : Nat)
    (hn : 0 < n) (hash : K → Nat) (R : Nat) (hR : 0 < R) :
    { model : Model K n //
      Implements hash hn R model.step ∧
        (∀ x : ℝ, model.classicalPeriod x ↔ ClassicalPeriod n R x) ∧
        (∀ (x : ℝ) (states : Nat → State K n) (calls : Nat → Call K),
          model.hovers x states calls ↔ Hovers hash hn R model.step x states calls) }

end Cslib.Algorithms.Lean.LinearProbingTombstones
