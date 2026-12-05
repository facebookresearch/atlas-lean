/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Fin.VecNotation
import all MathlibExt.Combinatorics.Enumerative.UniqueParkingSteps

/-! # A repeated step and a gap in a non-uniquely encoded parking function -/

namespace MetaMathlibExt

set_option quotPrecheck false in
local notation "statEnc" n:max f:max => fun i : Fin (n - 1) =>
  compare (f ⟨i.val, by have := i.isLt; omega⟩) (f ⟨i.val + 1, by have := i.isLt; omega⟩)

example : encWalk (encEntry (![1, 0, 0, 1] : Fin 4 → Fin 4)) 2 = -1 := by decide
example : IsParkingFunction 3 (![0, 0, 2] : Fin 3 → Fin 3) := by
  unfold IsParkingFunction IsPartialParkingFunction
  decide
example : statEnc 3 (![0, 0, 2] : Fin 3 → Fin 3) =
    statEnc 3 (![0, 0, 1] : Fin 3 → Fin 3) := by decide
example : (![0, 0, 2] : Fin 3 → Fin 3) ≠ ![0, 0, 1] := by decide

example : IsParkingFunction 3 (![0, 0, 1] : Fin 3 → Fin 3) := by
  unfold IsParkingFunction IsPartialParkingFunction
  decide

-- Two strict descents on three spots determine all three preferences.
private abbrev descending : Fin 3 → Fin 3 := ![2, 1, 0]

example : (descending 0 : ℕ) ≤ descending 1 + 1 ∧ ∃ j, descending j = 1 := by
  have hp : IsParkingFunction 3 descending := by
    unfold IsParkingFunction IsPartialParkingFunction
    decide
  have hu : ∀ g : Fin 3 → Fin 3, IsParkingFunction 3 g →
      statEnc 3 g = statEnc 3 descending → g = descending := by
    unfold IsParkingFunction IsPartialParkingFunction
    decide
  have h := unique_statEnc_adjacent_and_downward_closed 3 descending hp hu
  exact ⟨(h.1 0 1 (by decide)).2, h.2 2 1 (by decide) ⟨0, rfl⟩⟩

end MetaMathlibExt
