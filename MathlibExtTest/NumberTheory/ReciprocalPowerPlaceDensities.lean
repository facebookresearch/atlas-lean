/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ReciprocalPowerPlaceDensities

open MetaMathlibExt Filter Topology

example : Tendsto (fun n : ℕ ↦ (1 + (2 : ℝ) ^ n)⁻¹) atTop (𝓝 0) :=
  (all_place_limits_and_denominator_densities_for_reciprocal_power_sequences 2 (by decide)).1

example : ¬CauchySeq (fun n : ℕ ↦ (1 + (3 : ℚ_[2]) ^ n)⁻¹) :=
  ((all_place_limits_and_denominator_densities_for_reciprocal_power_sequences 3
    (by decide)).2 2).2.1 (by decide)

example : Tendsto (fun n : ℕ ↦
    (((Finset.range n).filter (fun j ↦ 2 ^ 2 ∣ 1 + 3 ^ (j + 1))).card : ℝ)
    / n) atTop (𝓝 (1 / 2)) := by
  have v : multiplicity 2 (3 + 1 : ℕ) = 2 := Nat.multiplicity_prime_pow 2
  have H := ((all_place_limits_and_denominator_densities_for_reciprocal_power_sequences 3
    (by decide)).2 2).2.2 2 (by decide)
  simpa only [show ¬(2 : ℕ) ∣ 3 by decide, dite_false, ite_true, v, le_refl,
    show (2 : ℕ) ≠ 1 by decide, ite_false] using H
