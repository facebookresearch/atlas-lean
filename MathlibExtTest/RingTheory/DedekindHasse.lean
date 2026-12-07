/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RingTheory.DedekindHasse
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-! # Tests for the Dedekind–Hasse criterion -/

open MathlibExt.RingTheory

-- The usual absolute value on ℤ has the required zero set (in particular, units are not zero).
example (a : ℤ) : a.natAbs = 0 ↔ a = 0 := Int.natAbs_eq_zero

example : (-1 : ℤ).natAbs = 1 := by decide

-- The signed coefficients can give a strictly smaller nonzero element; 2*6 - 10 = 2.
example : ¬ (10 : ℤ) ∣ 6 ∧ (2 * (6 : ℤ) - 1 * 10).natAbs = 2 ∧ 2 < (10 : ℤ).natAbs := by
  decide

-- Applying the criterion to ℤ gives a norm with a strict decrease even for a negative divisor.
example : ∃ (f : ℤ → ℕ) (l m : ℤ), f 0 = 0 ∧
    0 < f (l * 6 - m * (-10)) ∧ f (l * 6 - m * (-10)) < f (-10) := by
  obtain ⟨f, hf, hl⟩ := (isPrincipalIdealRing_iff_exists_dedekindHasseNorm ℤ).mp inferInstance
  obtain ⟨l, m, hpos, hlt⟩ := hl 6 (-10) (by decide) (by decide) (by decide)
  exact ⟨f, l, m, (hf 0).mpr rfl, hpos, hlt⟩

-- In the other direction, the usual integer remainder gives a witness for every eligible pair.
example : IsPrincipalIdealRing ℤ := by
  refine (isPrincipalIdealRing_iff_exists_dedekindHasseNorm ℤ).mpr
    ⟨Int.natAbs, fun _ => Int.natAbs_eq_zero, ?_⟩
  intro a b _ hb hba
  have hrem : a % b ≠ 0 := fun h => hba (Int.dvd_of_emod_eq_zero h)
  refine ⟨1, a / b, ?_⟩
  rw [one_mul, mul_comm (a / b) b, ← Int.emod_def]
  refine ⟨Int.natAbs_pos.mpr hrem, Int.ofNat_lt.mp ?_⟩
  rw [Int.natAbs_of_nonneg (Int.emod_nonneg _ hb), ← Int.abs_eq_natAbs]
  exact Int.emod_lt_abs _ hb
