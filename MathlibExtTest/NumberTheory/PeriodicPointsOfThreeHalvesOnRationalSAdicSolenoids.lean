/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.PeriodicPointsOfThreeHalvesOnRationalSAdicSolenoids

example :
    letI solenoidFivePrime : Fact (Nat.Prime 5) := ⟨by decide⟩
    let A := ℝ × ℚ_[2] × ℚ_[3] × ℚ_[5]
    ∃ G : AddSubgroup A, ∃ T : (A ⧸ G) ≃+ (A ⧸ G),
      Nat.card {x // Function.minimalPeriod T x = 6} = 114 := by
  intro A
  obtain ⟨lat, _, H⟩ :=
    MetaMathlibExt.periodic_points_of_three_halves_on_rational_s_adic_solenoids A
  obtain ⟨T, _, _, _, _, _, C, _⟩ := H 30 (by decide) (by decide)
  exact ⟨lat 30, T, (C rfl).2⟩
