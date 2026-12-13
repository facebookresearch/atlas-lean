/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.RestrictedSmoothMaximumCapacity
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

/-! # Extremal capacity and the effect of disallowing adjacent ones -/

open MetaMathlibExt

-- The alternating floor in the first basin below attains the bound. Flattening it gains
-- one unit of water but creates a forbidden pair of ones.
example :
    let u : Fin 8 → ℕ := ![1, 2, 3, 2, 1, 2, 2, 3]
    let v : Fin 8 → ℕ := ![1, 2, 3, 2, 1, 1, 2, 3]
    u ∈ restrictedSmoothWords 8 ∧ wordCapacity u = 5 ∧
      (capacityDist (restrictedSmoothWords 8)).natDegree = wordCapacity u ∧
      v ∈ smoothWords 8 ∧ v ∉ restrictedSmoothWords 8 ∧ wordCapacity v = 6 := by
  dsimp only
  rw [mem_restrictedSmoothWords_iff, mem_smoothWords_iff, mem_restrictedSmoothWords_iff]
  refine ⟨by decide, by decide, ?_, by decide, by decide, by decide⟩
  have h := restrictedSmoothWords_capacity_natDegree 1 0 (by decide) (by decide)
  change ((capacityDist (restrictedSmoothWords 8)).natDegree : ℤ) = 5 at h
  have val : wordCapacity (![1, 2, 3, 2, 1, 2, 2, 3] : Fin 8 → ℕ) = 5 := by decide
  rw [val]; exact Int.ofNat_inj.mp h

-- The model in Figure 4 has peak 8 and an alternating floor of length 5. Check the
-- word from its letters, independently of the maximum formula, then compare the two.
private def figFour : Fin 26 → ℕ :=
  fun i => if i.val < 8 then i.val + 1 else if i.val < 14 then 15 - i.val
    else if i.val < 19 then 1 + (i.val - 14) % 2 else i.val - 17

example : figFour ∈ restrictedSmoothWords 26 ∧ wordCapacity figFour = 75 := by
  constructor
  · rw [mem_restrictedSmoothWords_iff]; decide +kernel
  · decide +kernel

example : (capacityDist (restrictedSmoothWords 26)).natDegree = 75 := by
  have h := restrictedSmoothWords_capacity_natDegree 3 2 (by decide) (by decide)
  exact Int.ofNat_inj.mp (show ((capacityDist (restrictedSmoothWords 26)).natDegree : ℤ) = 75
    from h)
