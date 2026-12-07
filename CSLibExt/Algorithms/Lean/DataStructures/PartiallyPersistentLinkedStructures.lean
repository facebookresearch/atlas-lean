/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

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

end Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures

end

public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures

/-- A versioned snapshot map. Only indices through `latest` are visible; future entries are
irrelevant. The invariant records a legal operation between each pair of published neighbours. -/
private structure SnapshotHistory (Info : Type u)
    (informationFields pointerFields entries : Nat) where
  latest : Nat
  snapshotAt : Nat → Snapshot Info informationFields pointerFields entries
  zero_snapshot : snapshotAt 0 = emptySnapshot Info informationFields pointerFields entries
  adjacent : ∀ i, i < latest →
    ∃ finish, Operation Info informationFields pointerFields entries true (snapshotAt i) finish ∧
      finish.snapshot = snapshotAt (i + 1)

namespace SnapshotHistory

variable {Info : Type u} {informationFields pointerFields entries : Nat}

private def view (r : SnapshotHistory Info informationFields pointerFields entries) (v : Nat) :
    Option (Snapshot Info informationFields pointerFields entries) :=
  if v ≤ r.latest then some (r.snapshotAt v) else none

private theorem view_eq_some_iff (r : SnapshotHistory Info informationFields pointerFields entries)
    (v : Nat) (s : Snapshot Info informationFields pointerFields entries) :
    r.view v = some s ↔ v ≤ r.latest ∧ r.snapshotAt v = s := by
  by_cases h : v ≤ r.latest <;> simp [view, h]

private def append (r : SnapshotHistory Info informationFields pointerFields entries)
    (finish : OperationState Info informationFields pointerFields entries)
    (legal : Operation Info informationFields pointerFields entries true
      (r.snapshotAt r.latest) finish) :
    SnapshotHistory Info informationFields pointerFields entries := by
  let extendAt (j : Nat) := if j = r.latest + 1 then finish.snapshot else r.snapshotAt j
  refine ⟨r.latest + 1, extendAt, ?_, ?_⟩
  · have hzero : 0 ≠ r.latest + 1 := by omega
    simpa only [extendAt, if_neg hzero] using r.zero_snapshot
  · intro i hi
    by_cases htop : i = r.latest
    · subst i
      have hne : r.latest ≠ r.latest + 1 := by omega
      refine ⟨finish, ?_, ?_⟩
      · simpa only [extendAt, if_neg hne] using legal
      · simp [extendAt]
    · have hlt : i < r.latest := by omega
      have hne : i ≠ r.latest + 1 := by omega
      have hne' : i + 1 ≠ r.latest + 1 := by omega
      simpa only [extendAt, if_neg hne, if_neg hne'] using r.adjacent i hlt

private theorem view_append_latest
    (r : SnapshotHistory Info informationFields pointerFields entries)
    (finish : OperationState Info informationFields pointerFields entries)
    (legal : Operation Info informationFields pointerFields entries true
      (r.snapshotAt r.latest) finish) :
    (r.append finish legal).view (r.latest + 1) = some finish.snapshot := by
  simp [view, append]

private theorem view_append_of_le (r : SnapshotHistory Info informationFields pointerFields entries)
    (finish : OperationState Info informationFields pointerFields entries)
    (legal : Operation Info informationFields pointerFields entries true
      (r.snapshotAt r.latest) finish) (v : Nat) (hv : v ≤ r.latest) :
    (r.append finish legal).view v = r.view v := by
  have hv' : v ≤ r.latest + 1 := by omega
  have hne : v ≠ r.latest + 1 := by omega
  simp [view, append, hv, hv', hne]

end SnapshotHistory

/-- **Partially persistent linked structures.** For fixed numbers of information fields,
pointer fields, and named entry pointers, construct a reference representation of the
linked-structure model. Each operation starts with no accessed addresses. Access starts from
an entry or follows a pointer of a node already accessed in that operation. Primitive updates
allocate a fresh node with explicitly supplied information and null pointers, change one field
of an accessed node, or change an entry. Allocation marks its new address accessed immediately,
so a single update can create and link a node. Pointer writes can target only null or an address
already accessed in the same operation.

Version zero is empty. Read-only access can use any published version without modifying the
persistent state, but updates only use the newest version. Each legal update can publish its
result as the next version, preserving all earlier entry pointers and node fields exactly.
Zero-step operations are legal, so a no-op update can publish an identical snapshot. Full
persistence also permits updates to old versions; that contrast explains `update_spec`.

Source: J. R. Driscoll, N. Sarnak, D. D. Sleator and R. E. Tarjan,
*Making Data Structures Persistent*, Journal of Computer and System Sciences 38(1):86–124
(1989), §1, pp. 87–89, for the linked-structure model and partial-persistence contract.
The snapshot-history construction here makes no claim about time, space or node-copying cost. -/
def partiallyPersistentRepresentation (Info : Type u)
    (informationFields pointerFields entries : Nat) :
    Representation Info informationFields pointerFields entries := by
  let initial : SnapshotHistory Info informationFields pointerFields entries :=
    ⟨0, fun _ => emptySnapshot Info informationFields pointerFields entries, rfl,
      fun i hi => False.elim ((Nat.not_lt_zero i) hi)⟩
  refine
    { State := SnapshotHistory Info informationFields pointerFields entries
      initial := initial
      latest := SnapshotHistory.latest
      view := SnapshotHistory.view
      access := fun r v finish r' => r' = r ∧ ∃ s, r.view v = some s ∧
        Operation Info informationFields pointerFields entries false s finish
      update := fun r v finish r' => v = r.latest ∧
        (∃ s, r.view v = some s ∧
          Operation Info informationFields pointerFields entries true s finish) ∧
        r'.latest = r.latest + 1 ∧ r'.view (r.latest + 1) = some finish.snapshot ∧
        ∀ j, j ≤ r.latest → r'.view j = r.view j
      initial_latest := rfl
      version_zero := ?_
      existing_versions := ?_
      linear_history := ?_
      access_spec := fun _ _ _ _ => Iff.rfl
      update_spec := fun _ _ _ _ => Iff.rfl
      update_available := ?_ }
  · intro r
    exact (SnapshotHistory.view_eq_some_iff r _ _).2 ⟨Nat.zero_le _, r.zero_snapshot⟩
  · intro r v
    constructor
    · rintro ⟨s, hs⟩
      exact ((SnapshotHistory.view_eq_some_iff r v s).1 hs).1
    · intro hv
      exact ⟨r.snapshotAt v, (SnapshotHistory.view_eq_some_iff r v _).2 ⟨hv, rfl⟩⟩
  · intro r i s t hs ht
    obtain ⟨_, hs'⟩ := (SnapshotHistory.view_eq_some_iff r i s).1 hs
    obtain ⟨hi, ht'⟩ := (SnapshotHistory.view_eq_some_iff r (i + 1) t).1 ht
    rw [← hs', ← ht']
    exact r.adjacent i (by omega)
  · intro r s finish hs hfinish
    have hs' := ((SnapshotHistory.view_eq_some_iff r r.latest s).1 hs).2
    have legal : Operation Info informationFields pointerFields entries true
        (r.snapshotAt r.latest) finish := hs'.symm ▸ hfinish
    exact ⟨r.append finish legal, rfl, ⟨s, hs, hfinish⟩, rfl,
      r.view_append_latest finish legal, r.view_append_of_le finish legal⟩

end Cslib.Algorithms.Lean.PartiallyPersistentLinkedStructures
