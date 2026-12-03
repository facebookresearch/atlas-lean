/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.MeteredParkingOneVacancy

/-! # Endpoint and fiber checks for one-vacancy metered parking -/

open MetaMathlibExt Finset

-- At k = 0 both cars use spot zero. No empty-power endpoint is lost in either sum.
example : meteredOutcome 0 1 [0, 0] = [some 0, some 0] := by decide

example : meteredParkingCount 0 2 1 = 1 :=
  (meteredParkingCount_sub_two_pred 0).2.trans (by decide)

-- Prefix [0, 0] fills the two spaces. An equal final preference succeeds, one above it fails.
example : meteredOutcome 1 2 [0, 0, 0] = [some 0, some 1, some 0] ∧
    meteredOutcome 1 2 [0, 0, 1] = [some 0, some 1, none] := by decide

-- The zero-based first preference is 1 here: both final preferences can use the vacated spot.
example : meteredOutcome 1 2 [1, 0, 0] = [some 1, some 0, some 1] ∧
    meteredOutcome 1 2 [1, 0, 1] = [some 1, some 0, some 1] := by decide

-- With three spots the first-entry fibers have sizes 8, 5 and 3, with distinct weights.
private def firstEntryCount (i : ℕ) : ℕ :=
  (univ.filter fun f : Fin 3 → Fin 3 => IsParkingFunction 3 f ∧ (f 0).val + 1 = i).card

example : firstEntryCount 1 = 8 ∧ firstEntryCount 2 = 5 ∧ firstEntryCount 3 = 3 := by decide

example : meteredParkingCount 2 4 3 = 8 + 2 * 5 + 3 * 3 :=
  (meteredParkingCount_sub_two_pred 2).1.trans (by decide)

example : meteredParkingCount 2 4 3 = 27 :=
  (meteredParkingCount_sub_two_pred 2).2.trans (by decide)
