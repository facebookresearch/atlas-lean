/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Conics.MinusOneRamification

example : ⊤ ∈ Rat.quaternionNonsplitPlaces (-1) (-1) :=
  (Rat.quaternion_minus_one_ramification (b := -1) (by decide)).2.mpr (by decide)

-- For the Hamilton algebra the real place and exactly one finite prime ramify.
example : Rat.quaternionRamifiedPrimes (-1) (-1) = {⟨2, Nat.prime_two⟩} := by
  rw [(Rat.quaternion_minus_one_ramification (b := -1) (by decide)).1]
  ext p
  have h₁ : Rat.residueUnitPartModEight (-1) = -1 := by
    simpa using Rat.residueUnitPartModEight_two_pow_mul_intCast (k := 0) (c := -1) (by decide)
  change (if (p : ℕ) = 2 then (Rat.residueUnitPartModEight (-1)).val % 4 = 3
    else (p : ℕ) % 4 = 3 ∧ Odd (padicValRat p (-1))) ↔ p = ⟨2, Nat.prime_two⟩
  by_cases h : (p : ℕ) = 2
  · obtain rfl : p = ⟨2, Nat.prime_two⟩ := Subtype.ext h
    rw [ite_eq_left rfl, h₁]
    exact iff_of_true (by decide : (-1 : ZMod 8).val % 4 = 3) rfl
  · have hp : p ≠ ⟨2, Nat.prime_two⟩ := fun e ↦ h (congrArg Subtype.val e)
    simp [h, hp]
