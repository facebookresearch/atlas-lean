/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Finset.Card
public import Mathlib.Order.Interval.Set.Defs

/-!
# Single-disk external memory

The fast store contains `M` record locations and the disk has arbitrarily many. A transfer
uses a *window* of `B` consecutive disk locations, not necessarily aligned. It may use fewer
than `B` locations in that window, in any order. An I/O can copy records; in the simple variant
it moves them into empty slots. Internal operations cost no I/Os, but never introduce a record
not already resident. A record is a single opaque value rather than a string of bits.

## References

* A. Aggarwal and J. S. Vitter, *The Input/Output Complexity of Sorting and Related Problems*,
  Communications of the ACM 31 (1988), with `P = 1`: the sorting instance of §2, the opening
  paragraph of §3 (p. 1118) for the unaligned window, and Definition 3.1 for simple I/O. The
  model does without the aligned tracks of Definition 3.2.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ExternalMemory

/-- File, internal memory and block sizes in units of whole records: a file of `N = records`
records, `M = memory` internal slots and transfer windows of width `B = block`, with
`0 < B ≤ M < N`. -/
structure Config where
  /-- Size of the original file. -/
  records : ℕ
  /-- Number of internal slots. -/
  memory : ℕ
  /-- Width of a disk transfer window. -/
  block : ℕ
  /-- The block is nonempty. -/
  block_pos : 0 < block
  /-- At least one block fits in memory. -/
  block_le : block ≤ memory
  /-- The entire file does not fit in memory. -/
  memory_lt : memory < records

/-- A transfer window: a base disk address `base` and `count` lanes, each pairing a distinct
offset in `Fin B` (the disk address `base + offset`) with a distinct RAM slot. The window need not
be aligned: `base` is arbitrary, and the lanes may use fewer than `B` offsets, in any order. -/
structure Window (C : Config) where
  /-- First disk address in the window, counting from zero. -/
  base : ℕ
  /-- Number of selected positions (which may be zero). -/
  count : ℕ
  /-- Disk offsets within this single window. -/
  disk : Fin count ↪ Fin C.block
  /-- Corresponding locations in fast memory. -/
  ram : Fin count ↪ Fin C.memory

/-- Absolute disk address of a transfer lane. -/
def Window.address {C : Config} (w : Window C) (i : Fin w.count) : ℕ := w.base + w.disk i

theorem Window.address_mem {C : Config} (w : Window C) (i : Fin w.count) :
    w.address i ∈ Set.Ico w.base (w.base + C.block) := by
  have hi := (w.disk i).isLt
  unfold Window.address
  exact ⟨by omega, by omega⟩

/-- Distinct lanes of a window address distinct disk slots. -/
theorem Window.address_injective {C : Config} (w : Window C) : Function.Injective w.address := by
  intro i j h
  exact w.disk.injective (Fin.ext (Nat.add_left_cancel h))

theorem Window.count_le {C : Config} (w : Window C) : w.count ≤ C.block := by
  simpa using Fintype.card_le_of_injective w.disk w.disk.injective

/-- The two stores, with `none` for an empty slot. -/
structure Stores (C : Config) (α : Type*) where
  /-- Internal memory. -/
  ram : Fin C.memory → Option α
  /-- Disk slots; addresses are unbounded. -/
  disk : ℕ → Option α

variable {C : Config} {α : Type*}

/-- A free operation within internal memory: the disk is unchanged, and every record in the new
internal memory was already resident. It may discard, rearrange or duplicate whole resident
records, but it cannot manufacture a fresh one. -/
def Internal (s t : Stores C α) : Prop :=
  t.disk = s.disk ∧ ∀ j a, t.ram j = some a → ∃ i, s.ram i = some a

/-- Input copies selected disk slots to their matched memory locations. With `erase = true`,
the source slots are cleared; with `erase = false` they remain. Unselected slots are unchanged. -/
def Input (w : Window C) (erase : Bool) (s t : Stores C α) : Prop :=
  (∀ i, t.ram (w.ram i) = s.disk (w.address i)) ∧
  (∀ j, (∀ i, w.ram i ≠ j) → t.ram j = s.ram j) ∧
  (∀ i, t.disk (w.address i) = if erase then none else s.disk (w.address i)) ∧
  (∀ j, (∀ i, w.address i ≠ j) → t.disk j = s.disk j)

/-- Output copies selected memory slots to their matched disk locations, optionally clearing
those memory slots. Unselected slots of both stores keep their contents. -/
def Output (w : Window C) (erase : Bool) (s t : Stores C α) : Prop :=
  (∀ i, t.disk (w.address i) = s.ram (w.ram i)) ∧
  (∀ j, (∀ i, w.address i ≠ j) → t.disk j = s.disk j) ∧
  (∀ i, t.ram (w.ram i) = if erase then none else s.ram (w.ram i)) ∧
  (∀ j, (∀ i, w.ram i ≠ j) → t.ram j = s.ram j)

/-- A simple input moves records, instead of copying them, into previously empty RAM slots. -/
def SimpleInput (w : Window C) (s t : Stores C α) : Prop :=
  Input w true s t ∧ ∀ i, s.ram (w.ram i) = none

/-- A simple output moves records into previously empty disk slots. -/
def SimpleOutput (w : Window C) (s t : Stores C α) : Prop :=
  Output w true s t ∧ ∀ i, s.disk (w.address i) = none

/-- A finite computation using exactly the indicated number of single-disk I/Os. The index
counts input and output but not an internal rearrangement. -/
inductive Run : ℕ → Stores C α → Stores C α → Prop where
  /-- Empty trace. -/
  | nil (s) : Run 0 s s
  /-- Execute an internal step after the prefix. -/
  | internal {n s t u} : Run n s t → Internal t u → Run n s u
  /-- Execute one input after the prefix. -/
  | input {n s t u} (w : Window C) (erase : Bool) : Run n s t → Input w erase t u → Run (n + 1) s u
  /-- Execute one output after the prefix. -/
  | output {n s t u} (w : Window C) (erase : Bool) :
      Run n s t → Output w erase t u → Run (n + 1) s u

/-- Internal computation alone cannot change a disk slot. -/
theorem Run.disk_eq_of_zero {s t : Stores C α} (h : Run 0 s t) : t.disk = s.disk := by
  generalize hn : 0 = k at h
  induction h with
  | nil => rfl
  | internal _ hi ih => exact hi.1.trans (ih hn)
  | input => omega
  | output => omega

/-- Concatenating two runs adds their I/O counts. -/
theorem Run.trans {m n : ℕ} {s t u : Stores C α} (h : Run m s t) (k : Run n t u) :
    Run (m + n) s u := by
  induction k with
  | nil => simpa using h
  | internal _ hi ih => exact .internal (ih h) hi
  | input w erase _ hi ih => exact .input w erase (ih h) hi
  | output w erase _ hi ih => exact .output w erase (ih h) hi

/-- Initial configuration: the `N` records appear at disk addresses `0, …, N-1`; the rest of
the disk and the whole internal memory are empty. This also represents a desired final file. -/
def file (C : Config) (f : Fin C.records → α) : Stores C α :=
  ⟨fun _ => none, fun j => if h : j < C.records then some (f ⟨j, h⟩) else none⟩

/-- Some run with exactly `ios` I/Os takes the file `f` to the file `g`. This is the physical
routing problem, with the desired order known in advance, *not* the comparison problem of
discovering how the keys are ordered. -/
def Routes (C : Config) (f g : Fin C.records → α) (ios : ℕ) : Prop := Run ios (file C f) (file C g)

/-- Distinct initial and final orderings cannot be achieved with zero I/Os. -/
theorem Routes.eq_of_zero {f g : Fin C.records → α} (h : Routes C f g 0) : g = f := by
  funext i
  have hh := congrFun h.disk_eq_of_zero i.val
  simpa [file, i.isLt] using hh

end Cslib.Algorithms.Lean.ExternalMemory
