/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1F4Dissection
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Quotient-form test for the three-dissection

Recover all three summands of the quotient identity in the fraction field of integer power
series. Every denominator is nonzero because its Euler factors have constant coefficient one.

Source: James A. Sellers, *Elementary Proofs of Congruences for POND and PEND Partitions*,
Journal of Integer Sequences 27 (2024), Article 24.4.7, Lemma 7 (`jis-2024-24.4.7-lem-7`).
-/

open PowerSeries MetaMathlibExt

namespace MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1F4Dissection

private abbrev K := FractionRing ℤ⟦X⟧

private noncomputable def f (k : ℕ) : K := algebraMap ℤ⟦X⟧ K (qEulerProduct k)

private noncomputable def q : K := algebraMap ℤ⟦X⟧ K X

example :
    f 2 / (f 1 * f 4) =
      f 18 ^ 9 / (f 3 ^ 2 * f 9 ^ 3 * f 12 ^ 2 * f 36 ^ 3) +
        q * f 6 ^ 2 * f 18 ^ 3 / (f 3 ^ 3 * f 12 ^ 3) +
        q ^ 2 * f 6 ^ 4 * f 9 ^ 3 * f 36 ^ 3 / (f 3 ^ 4 * f 12 ^ 4 * f 18 ^ 3) := by
  have nz (k : ℕ) (hk : 1 ≤ k) : f k ≠ 0 := by
    change algebraMap ℤ⟦X⟧ K (qEulerProduct k) ≠ 0
    rw [← map_zero (algebraMap ℤ⟦X⟧ K)]
    apply (IsFractionRing.injective ℤ⟦X⟧ K).ne
    intro hz
    have hc := constantCoeff_qEulerProduct hk
    rw [hz, map_zero] at hc
    exact zero_ne_one hc
  have h := congrArg (algebraMap ℤ⟦X⟧ K) f2_div_f1_f4_dissection
  simp only [map_mul, map_pow, map_add] at h
  change f 2 * f 3 ^ 4 * f 9 ^ 3 * f 12 ^ 4 * f 18 ^ 3 * f 36 ^ 3 =
    f 1 * f 3 ^ 2 * f 4 * f 12 ^ 2 * f 18 ^ 12 +
      q * f 1 * f 3 * f 4 * f 6 ^ 2 * f 9 ^ 3 * f 12 * f 18 ^ 6 * f 36 ^ 3 +
      q ^ 2 * f 1 * f 4 * f 6 ^ 4 * f 9 ^ 6 * f 36 ^ 6 at h
  field_simp [nz 1 (by decide), nz 3 (by decide), nz 4 (by decide), nz 9 (by decide),
    nz 12 (by decide), nz 18 (by decide), nz 36 (by decide)]
  linear_combination h

end MathlibExtTest.Combinatorics.Enumerative.Partition.PondPendCongruencesF2DivF1F4Dissection
