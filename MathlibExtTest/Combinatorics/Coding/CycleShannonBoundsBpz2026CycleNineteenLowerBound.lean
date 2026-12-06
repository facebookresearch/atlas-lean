/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenLowerBound
import Mathlib.Tactic.NormNum

/-!
# Consequences of the nineteen-cycle capacity bound

The code coordinate of the final BPZ nineteen-cycle profile exceeds `7666 ^ 4096`, so the BPZ
root-rate bound implies that the nineteen-cycle capacity is at least `7666 ^ (1/4)`, the rate
of a code of size `7666` in length four; it also gives the capacity bound nine directly.

Source: Pjotr Buys, Sven Polak and Jeroen Zuiddam,
*Lean-verified lower bounds for the Shannon capacity of odd cycles*, arXiv:2607.29681v1
(2026).
-/

namespace MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenLowerBound

open MathlibExt.Combinatorics.Coding.CycleGraphCode
open MathlibExt.Combinatorics.Coding.CycleShannonBoundsWanted

/-- The final profile strictly beats 4096 copies of a code of size `7666` in length four. -/
example : 7666 ^ 4096 < bpzC19Pi4096.code.toNat := by decide +kernel

/-- The capacity of the nineteen-cycle is at least `7666 ^ (1/4)`. -/
example : (7666 : ENNReal) ^ ((4 : ℝ)⁻¹) ≤ shannonCapacityCycle 19 := by
  have hcard : 7666 ^ 4096 ≤ bpzC19Pi4096.code.toNat := by decide +kernel
  calc
    (7666 : ENNReal) ^ ((4 : ℝ)⁻¹) = ((7666 : ENNReal) ^ 4096) ^ ((16384 : ℝ)⁻¹) := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    _ ≤ (bpzC19Pi4096.code.toNat : ENNReal) ^ ((16384 : ℝ)⁻¹) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact_mod_cast hcard
    _ ≤ shannonCapacityCycle 19 := by
      simpa only [ENNReal.rpow_eq_pow] using bpz2026CycleNineteenLowerBound

/-- The capacity of the nineteen-cycle is at least nine. -/
example : (9 : ENNReal) ≤ shannonCapacityCycle 19 := by
  have hcard : 9 ^ 16384 ≤ bpzC19Pi4096.code.toNat := by decide +kernel
  calc
    (9 : ENNReal) = ((9 : ENNReal) ^ 16384) ^ ((16384 : ℝ)⁻¹) :=
      (ENNReal.pow_rpow_inv_natCast (by decide : (16384 : ℕ) ≠ 0) (9 : ENNReal)).symm
    _ ≤ (bpzC19Pi4096.code.toNat : ENNReal) ^ ((16384 : ℝ)⁻¹) := by
      apply ENNReal.rpow_le_rpow _ (by norm_num)
      exact_mod_cast hcard
    _ ≤ shannonCapacityCycle 19 := by
      simpa only [ENNReal.rpow_eq_pow] using bpz2026CycleNineteenLowerBound

end MathlibExtTest.Combinatorics.Coding.CycleShannonBoundsBpz2026CycleNineteenLowerBound
