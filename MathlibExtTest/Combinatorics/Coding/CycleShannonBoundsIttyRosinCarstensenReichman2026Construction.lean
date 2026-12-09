/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsIttyRosinCarstensenReichman2026Construction
import Mathlib.Tactic.NormNum

/-!
# The tenth-power code gives the tenth-root capacity bound

The 134753-word construction yields the capacity lower bound `134753 ^ (10⁻¹)`, which
strictly improves on the fifth-root rate from 367 words since `367 ^ 2 = 134689 < 134753`.
The witness also directly supplies a code with more than `367 ^ 2` words.

Source: Itty--Rosin--Carstensen--Reichman, arXiv:2607.21517, tenth-power construction.
-/

namespace MathlibExtTest.Combinatorics.Coding
namespace CycleShannonBoundsIttyRosinCarstensenReichman2026Construction

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

example : ENNReal.rpow 134753 ((10 : ℝ)⁻¹) ≤ shannonCapacityCycle 7 :=
  cycleConstruction_implies_lowerBound 7 10 134753 (by decide)
    ittyRosinCarstensenReichman2026Construction

example : ENNReal.rpow 367 ((5 : ℝ)⁻¹) < shannonCapacityCycle 7 := by
  have h := cycleConstruction_implies_lowerBound 7 10 134753 (by decide)
    ittyRosinCarstensenReichman2026Construction
  refine lt_of_lt_of_le ?_ h
  apply (ENNReal.rpow_lt_rpow_iff (by norm_num : (0 : ℝ) < 10)).mp
  change ((367 : ENNReal) ^ ((5 : ℝ)⁻¹)) ^ (10 : ℝ) <
    ((134753 : ENNReal) ^ ((10 : ℝ)⁻¹)) ^ (10 : ℝ)
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num

example : ∃ A : Finset (Fin 10 → ZMod 7), IsCycleCode 7 A ∧ 367 ^ 2 < A.card := by
  obtain ⟨A, hA, hcard⟩ := ittyRosinCarstensenReichman2026Construction
  exact ⟨A, hA, by rw [hcard]; decide⟩

end CycleShannonBoundsIttyRosinCarstensenReichman2026Construction
end MathlibExtTest.Combinatorics.Coding
