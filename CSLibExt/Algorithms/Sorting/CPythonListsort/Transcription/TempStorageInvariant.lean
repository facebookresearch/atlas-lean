/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import CSLibExt.Algorithms.Sorting.CPythonListsort.Transcription.MergeState

/-!
# Temporary merge-storage representation invariant

CPython stores temporary keys and optional values in one raw pointer block.
In the Lean model each logical cell is either uninitialised (`none`) or holds an
entry pairing a key with its optional value. In keyed mode (`hasValues = true`)
a logical cell represents two physical pointer slots, otherwise one.  The
invariant below connects that abstraction to `alloced` and to the fixed inline
buffer.
-/

namespace CPythonListsort

universe u v

variable {κ : Type u} {ν : Type v}

namespace TempStorage

/-- Number of raw pointer slots used per logical temporary entry. -/
def multiplier (storage : TempStorage κ ν) : Nat :=
  if storage.hasValues then 2 else 1

/-- Number of raw pointer slots represented by the logical cell array. -/
def physicalSlots (storage : TempStorage κ ν) : Nat :=
  storage.multiplier * storage.cells.size

/-- The temporary backing is inline or heap, rather than released. -/
def Live (storage : TempStorage κ ν) : Prop :=
  storage.backing ≠ .released

end TempStorage

/--
Reachability invariant for temporary merge storage. Inline storage must fit the
256 raw pointer slots in `temparray`; keyed entries consume two pointer slots.
Heap storage records the same one-or-two-slot multiplier used by
`merge_getmem`. In the released case, `cells` is empty but there is deliberately
no relationship to `alloced`: pinned `merge_freemem` clears `a.keys` while
leaving `alloced` stale. `hasValues` likewise remains available as mode
metadata.
-/
def TempStorageInv (storage : TempStorage κ ν) (alloced : PySSize) : Prop :=
  match storage.backing with
  | .inline =>
      storage.cells.size = alloced.toNat ∧
        storage.multiplier * alloced.toNat ≤ MERGESTATE_TEMP_SIZE
  | .heap =>
      storage.cells.size = alloced.toNat ∧
        storage.physicalSlots = storage.multiplier * alloced.toNat
  | .released => storage.cells.isEmpty

namespace TempStorageInv

variable {storage : TempStorage κ ν} {alloced : PySSize}

/-- If `TempStorageInv storage alloced` holds and the storage is live (not released),
then it has exactly `alloced.toNat` logical cells. -/
theorem cells_size_eq_of_live (hInv : TempStorageInv storage alloced)
    (hLive : storage.Live) : storage.cells.size = alloced.toNat := by
  cases hBacking : storage.backing with
  | inline =>
      have hInline : storage.cells.size = alloced.toNat ∧
          storage.multiplier * alloced.toNat ≤ MERGESTATE_TEMP_SIZE := by
        simpa only [TempStorageInv, hBacking] using hInv
      exact hInline.1
  | heap =>
      have hHeap : storage.cells.size = alloced.toNat ∧
          storage.physicalSlots = storage.multiplier * alloced.toNat := by
        simpa only [TempStorageInv, hBacking] using hInv
      exact hHeap.1
  | released =>
      rw [TempStorage.Live] at hLive
      exact (hLive hBacking).elim

/-- If `TempStorageInv storage alloced` holds, the storage is live and
`i < alloced.toNat`, then key slot `i` lies within the represented physical slots. -/
theorem keySlot_lt_physicalSlots_of_live_of_lt_alloced (hInv : TempStorageInv storage alloced)
    (hLive : storage.Live) {i : Nat} (hi : i < alloced.toNat) :
    i < storage.physicalSlots := by
  rw [TempStorage.physicalSlots, cells_size_eq_of_live hInv hLive]
  simp only [TempStorage.multiplier]
  split <;> omega

/-- If `TempStorageInv storage alloced` holds, the storage is live, it is in keyed
mode (`hasValues = true`) and `i < alloced.toNat`, then the matching value slot
`alloced.toNat + i` lies within the represented physical slots. -/
theorem valueSlot_lt_physicalSlots_of_live_of_hasValues_of_lt_alloced
    (hInv : TempStorageInv storage alloced)
    (hLive : storage.Live) (hValues : storage.hasValues = true)
    {i : Nat} (hi : i < alloced.toNat) :
    alloced.toNat + i < storage.physicalSlots := by
  rw [TempStorage.physicalSlots, cells_size_eq_of_live hInv hLive]
  simp [TempStorage.multiplier, hValues]
  omega

end TempStorageInv

end CPythonListsort
