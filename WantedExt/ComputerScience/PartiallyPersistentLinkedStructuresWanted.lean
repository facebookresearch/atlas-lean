/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Finset.Insert
public import Mathlib.Logic.Function.Basic
public import Mathlib.Logic.Relation

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures

/-- A node: `informationFields` information fields, each holding a value of `Info`, and
`pointerFields` pointer fields, each holding a natural-number address or `none` (the null
pointer). Every node has this layout. -/
structure Node (Info : Type u) (informationFields pointerFields : Nat) where
  information : Fin informationFields → Info
  pointers : Fin pointerFields → Option Nat

/-- A snapshot, with natural-number addresses and a fixed set of named entries. -/
structure Snapshot (Info : Type u) (informationFields pointerFields entries : Nat) where
  nodes : Nat → Option (Node Info informationFields pointerFields)
  entry : Fin entries → Option Nat

/-- The initial linked structure has no allocated nodes and only null entries. -/
def emptySnapshot (Info : Type u) (informationFields pointerFields entries : Nat) :
    Snapshot Info informationFields pointerFields entries :=
  ⟨fun _ => none, fun _ => none⟩

/-- The state during an operation: the current snapshot together with the finite set of
addresses accessed so far in that operation. -/
structure OperationState (Info : Type u) (informationFields pointerFields entries : Nat) where
  snapshot : Snapshot Info informationFields pointerFields entries
  accessed : Finset Nat

/-- A pointer write may refer only to null or an address already accessed. -/
def targetAllowed (accessed : Finset Nat) (target : Option Nat) : Prop :=
  target = none ∨ ∃ a, target = some a ∧ a ∈ accessed

/-- Access steps and primitive updates; `writable = false` allows only access. -/
inductive Step (Info : Type u) (informationFields pointerFields entries : Nat)
    (writable : Bool) :
    OperationState Info informationFields pointerFields entries →
      OperationState Info informationFields pointerFields entries → Prop where
  | entry (s : OperationState Info informationFields pointerFields entries)
      (e : Fin entries) (a : Nat) (n : Node Info informationFields pointerFields)
      (target : s.snapshot.entry e = some a) (allocated : s.snapshot.nodes a = some n) :
      Step Info informationFields pointerFields entries writable s
        { s with accessed := insert a s.accessed }
  | pointer (s : OperationState Info informationFields pointerFields entries)
      (a b : Nat) (n m : Node Info informationFields pointerFields) (f : Fin pointerFields)
      (seen : a ∈ s.accessed) (source : s.snapshot.nodes a = some n)
      (target : n.pointers f = some b) (allocated : s.snapshot.nodes b = some m) :
      Step Info informationFields pointerFields entries writable s
        { s with accessed := insert b s.accessed }
  | create (s : OperationState Info informationFields pointerFields entries)
      (a : Nat) (values : Fin informationFields → Info) (write : writable = true)
      (fresh : s.snapshot.nodes a = none) :
      Step Info informationFields pointerFields entries writable s
        { snapshot := { s.snapshot with
            nodes := Function.update s.snapshot.nodes a (some ⟨values, fun _ => none⟩) }
          accessed := insert a s.accessed }
  | information (s : OperationState Info informationFields pointerFields entries)
      (a : Nat) (n : Node Info informationFields pointerFields)
      (f : Fin informationFields) (value : Info) (write : writable = true)
      (seen : a ∈ s.accessed) (allocated : s.snapshot.nodes a = some n) :
      Step Info informationFields pointerFields entries writable s
        { s with snapshot := { s.snapshot with
            nodes := Function.update s.snapshot.nodes a
              (some { n with information := Function.update n.information f value }) } }
  | writePointer (s : OperationState Info informationFields pointerFields entries)
      (a : Nat) (n : Node Info informationFields pointerFields)
      (f : Fin pointerFields) (target : Option Nat) (write : writable = true)
      (seen : a ∈ s.accessed) (allocated : s.snapshot.nodes a = some n)
      (allowed : targetAllowed s.accessed target) :
      Step Info informationFields pointerFields entries writable s
        { s with snapshot := { s.snapshot with
            nodes := Function.update s.snapshot.nodes a
              (some { n with pointers := Function.update n.pointers f target }) } }
  | writeEntry (s : OperationState Info informationFields pointerFields entries)
      (e : Fin entries) (target : Option Nat) (write : writable = true)
      (allowed : targetAllowed s.accessed target) :
      Step Info informationFields pointerFields entries writable s
        { s with snapshot := { s.snapshot with
            entry := Function.update s.snapshot.entry e target } }

/-- An operation from the snapshot `start` to the state `finish`: a finite sequence of zero or
more steps (with the given `writable` flag) from `start`, with no address accessed yet, to
`finish`. -/
def Operation (Info : Type u) (informationFields pointerFields entries : Nat)
    (writable : Bool) (start : Snapshot Info informationFields pointerFields entries)
    (finish : OperationState Info informationFields pointerFields entries) : Prop :=
  Relation.ReflTransGen (Step Info informationFields pointerFields entries writable)
    ⟨start, ∅⟩ finish

/-- A representation exposes snapshots as semantic observations. Its operation relations
accept exactly the legal operations; publication retains every previously visible snapshot. -/
structure Representation (Info : Type u) (informationFields pointerFields entries : Nat) where
  State : Type u
  initial : State
  latest : State → Nat
  view : State → Nat → Option (Snapshot Info informationFields pointerFields entries)
  access : State → Nat → OperationState Info informationFields pointerFields entries →
    State → Prop
  update : State → Nat → OperationState Info informationFields pointerFields entries →
    State → Prop
  initial_latest : latest initial = 0
  version_zero : ∀ r, view r 0 = some (emptySnapshot Info informationFields pointerFields entries)
  existing_versions : ∀ r v, (∃ h, view r v = some h) ↔ v ≤ latest r
  linear_history : ∀ r i h h', view r i = some h → view r (i + 1) = some h' →
    ∃ finish, Operation Info informationFields pointerFields entries true h finish ∧
      finish.snapshot = h'
  access_spec : ∀ r v finish r', access r v finish r' ↔
    r' = r ∧ ∃ h, view r v = some h ∧
      Operation Info informationFields pointerFields entries false h finish
  update_spec : ∀ r v finish r', update r v finish r' ↔
    v = latest r ∧
    (∃ h, view r v = some h ∧
      Operation Info informationFields pointerFields entries true h finish) ∧
    latest r' = latest r + 1 ∧ view r' (latest r + 1) = some finish.snapshot ∧
    ∀ j, j ≤ latest r → view r' j = view r j
  update_available : ∀ r h finish, view r (latest r) = some h →
    Operation Info informationFields pointerFields entries true h finish →
    ∃ r', update r (latest r) finish r'

/-- **Partially persistent linked structures.** For fixed numbers of information fields,
pointer fields, and named entry pointers, provide a representation of the linked-structure
model above. Access follows entries or pointers of nodes already accessed in that operation.
Primitive updates allocate a fresh node with explicitly supplied information and null pointers,
change one field of an accessed node, or change an entry; pointer writes target null or an
already accessed node. Version zero is empty. Update operation `i + 1` produces version `i + 1`
from version `i`. Every existing version admits access without modification, updates apply only
to the newest version, and publishing preserves older entry pointers and node fields exactly.
Full persistence also permits updates to older versions; that contrast explains the restriction
in `update_spec`. No time or space bound is asserted.

Source: J. R. Driscoll, N. Sarnak, D. D. Sleator and R. E. Tarjan,
*Making Data Structures Persistent*, Journal of Computer and System Sciences 38(1):86–124
(1989), §1, pp. 87–89,
https://www.cs.cmu.edu/~sleator/papers/making-data-structures-persistent.pdf. -/
def_wanted partiallyPersistentRepresentation (Info : Type u)
    (informationFields pointerFields entries : Nat) :
    Representation Info informationFields pointerFields entries

end Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures
