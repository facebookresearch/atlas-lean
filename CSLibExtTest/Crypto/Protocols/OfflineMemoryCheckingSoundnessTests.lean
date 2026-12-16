/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Crypto.Protocols.OfflineMemoryCheckingSoundness
import Mathlib.Data.Fin.VecNotation

/-!
# Tests for `CSLibExt.Crypto.Protocols.OfflineMemoryCheckingSoundness`

* On two cells, the latest entry is the initial entry before the first write to a cell and the
  latest write afterwards, and an honest run is accepted.
* A read that reports a value before it is written is rejected.
-/

set_option autoImplicit false

namespace Cslib.Crypto.Protocols.OfflineMemoryCheckingSoundnessTests

open Cslib.Crypto.Protocols.OfflineMemoryChecking

/-- Three steps on the cells `true` and `false`: steps `0` and `2` access `true`, step `1`
accesses `false`. -/
private def addr₃ : Fin 3 → Bool := fun s => s.val ≠ 1

/-- The written values `3`, `4` and `5`. -/
private def wr₃ : Fin 3 → ℕ := fun s => s.val + 3

/-- Both cells start with `0`. -/
private def init₀ : Bool → ℕ := fun _ => 0

-- Before step `1`, the cell `false` still holds its initial entry; before step `2`, the cell
-- `true` holds the write of step `0`; after all steps, each cell holds its last write.
example : latestEntry init₀ addr₃ wr₃ 1 false = (0, 0) := by decide
example : latestEntry init₀ addr₃ wr₃ 2 true = (3, 1) := by decide
example : latestEntry init₀ addr₃ wr₃ 3 true = (5, 3) := by decide
example : latestEntry init₀ addr₃ wr₃ 3 false = (4, 2) := by decide

-- The honest run, whose reads and final snapshot are the latest entries, is accepted.
example : Accepts init₀ addr₃ ![(0, 0), (0, 0), (3, 1)] wr₃
    (fun a => if a then (5, 3) else (4, 2)) :=
  (accepts_iff_latestEntry _ _ _ _ _).2 ⟨by decide, by decide⟩

-- A first read that reports the value `1`, which is written only later, is rejected.
example : ¬ Accepts (fun _ : Unit => 0) (fun _ => ()) ![(1, 1), (0, 0)] ![2, 1]
    (fun _ => (2, 2)) := fun h =>
  absurd (((accepts_iff_latestEntry _ _ _ _ _).1 h).1 0) (by decide)

end Cslib.Crypto.Protocols.OfflineMemoryCheckingSoundnessTests
