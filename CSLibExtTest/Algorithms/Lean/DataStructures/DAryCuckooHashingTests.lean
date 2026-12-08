/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.DAryCuckooHashing

/-!
# Tests for d-ary cuckoo hashing

Client examples exercise the candidate scan of `query` and the charges of `delete`: a miss
on the first candidate and a hit on the second returns the second slot after two
examinations, and deleting there charges seven, clears that slot and keeps the other; a
repeated missed candidate still counts two examinations.
-/

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.DAryCuckooHashingTests

open Cslib.Algorithms.Lean.DAryCuckooHashing

/-- Two hash functions sending every key to slot `0` and slot `1`. -/
private def hTwo : Fin 2 → Nat → Fin 2 := fun i _ => i

/-- Two hash functions that both send every key to slot `0`. -/
private def hSame : Fin 2 → Nat → Fin 2 := fun _ _ => 0

/-- Key `5` stored in slot `1`, slot `0` empty. -/
private def slotsOne : Fin 2 → Option Nat := fun y => if y = 1 then some 5 else none

example : query hTwo slotsOne 5 = (some 1, 2) := by decide

example : (delete hTwo slotsOne 5).2 = 7 := by decide

example : (delete hTwo slotsOne 5).1 1 = none := by decide

example : (delete hTwo slotsOne 5).1 0 = slotsOne 0 := by decide

example : query hSame slotsOne 5 = (none, 2) := by decide

example : (delete hSame slotsOne 5).2 = 6 := by decide

end Cslib.Algorithms.Lean.DAryCuckooHashingTests
