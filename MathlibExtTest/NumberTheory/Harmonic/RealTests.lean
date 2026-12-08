/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.Harmonic.Real

/-! # Tests for harmonic numbers at real arguments -/

namespace RealHarmonicTests

private theorem harmonic_half :
    Real.harmonicNumber (1 / 2) = ∫ t in (0 : ℝ)..1, (1 - t ^ (1 / 2 : ℝ)) / (1 - t) :=
  Real.harmonicNumber_eq_integral (1 / 2)

private theorem harmonic_at_zero : Real.harmonicNumber 0 = 0 := by
  simpa only [Nat.cast_zero, harmonic_zero, Rat.cast_zero] using Real.harmonicNumber_natCast 0

private theorem harmonic_two : Real.harmonicNumber 2 = 3 / 2 := by
  have h := Real.harmonicNumber_natCast 2
  norm_num [harmonic_succ] at h
  exact h

private theorem harmonic_three_halves_ge_one : 1 ≤ Real.harmonicNumber (3 / 2) := by
  have h := Real.monotoneOn_harmonicNumber (a := 1) (b := 3 / 2)
    (by norm_num [Set.mem_Ici]) (by norm_num [Set.mem_Ici]) (by norm_num)
  have hOne := Real.harmonicNumber_natCast 1
  norm_num [harmonic_succ] at hOne
  rwa [hOne] at h

end RealHarmonicTests
