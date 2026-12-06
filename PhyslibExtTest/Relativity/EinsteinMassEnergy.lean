/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Relativity.EinsteinMassEnergy
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Tests of Einstein's mass-loss argument

Concrete and boundary checks of the pulse, conservation and quadratic-limit API.

## i. Overview

The nonzero example uses `c = 5`, `v = 3`, hence `γ = 5/4`. The two-frame example
establishes positive kinetic-energy loss, with nonzero kinetic energies and a shared offset.
The complete-model examples demonstrate positive mass loss and supply consistent energy
functions and both Newtonian limits to the full conservation theorem. A non-unit-speed witness
uses Newtonian post-emission kinetic energy and rest energy unrelated to mass times `c²`.
These are consistency witnesses for the hypotheses, not additional physics claims. Tests also
check negative speeds, zero emission, and the excluded light-speed boundary of the factor.

## ii. Key results

Concrete instances of the production results with independently specified values.

## iii. Table of contents

* A. Pulse and conservation examples
* B. Quadratic limits and mass loss

## iv. References

See `PhyslibExt/Relativity/EinsteinMassEnergy.lean`.
-/

set_option linter.mathlibStandardSet false

open Filter Topology EinsteinMassEnergy

/-! ## A. Pulse and conservation examples -/

-- The source expression at rest, including arbitrary angle and light speed.
example (L c φ : ℝ) :
    L / 2 * LorentzGroup.γ (0 / c) * (1 - 0 * Real.cos φ / c) +
      L / 2 * LorentzGroup.γ (0 / c) * (1 + 0 * Real.cos φ / c) = L := by
  rw [opposite_pulses_sum]
  simp

-- Nonzero transformed radiation: L = 8 gives total energy 10 at v/c = 3/5.
example (φ : ℝ) :
    8 / 2 * LorentzGroup.γ (3 / 5) * (1 - 3 * Real.cos φ / 5) +
      8 / 2 * LorentzGroup.γ (3 / 5) * (1 + 3 * Real.cos φ / 5) = 10 := by
  rw [opposite_pulses_sum]
  norm_num [LorentzGroup.γ]

-- Negative observer speed gives the same total energy.
example (φ : ℝ) :
    8 / 2 * LorentzGroup.γ (-3 / 5) * (1 - (-3) * Real.cos φ / 5) +
      8 / 2 * LorentzGroup.γ (-3 / 5) * (1 + (-3) * Real.cos φ / 5) = 10 := by
  rw [opposite_pulses_sum]
  norm_num [LorentzGroup.γ]

-- Zero emission has zero transformed total energy even at nonzero speed.
example (v c φ : ℝ) :
    0 / 2 * LorentzGroup.γ (v / c) * (1 - v * Real.cos φ / c) +
      0 / 2 * LorentzGroup.γ (v / c) * (1 + v * Real.cos φ / c) = 0 := by
  rw [opposite_pulses_sum]
  simp

-- The same nonzero offset C = 1 is used for both body states.
example : (6 : ℝ) - 4 = 8 * (LorentzGroup.γ (3 / 5) - 1) := by
  exact kinetic_energy_loss 12 4 19 9 6 4 1 8 3 5
    (by norm_num) (by norm_num [LorentzGroup.γ]) (by norm_num) (by norm_num)

-- The totalized expression at light speed is not a physical Lorentz factor.
example : LorentzGroup.γ (1 : ℝ) = 0 := by
  norm_num [LorentzGroup.γ]

/-! ## B. Quadratic limits and mass loss -/

-- A nonzero rationalized quotient, with all domain conditions exercised.
example : (LorentzGroup.γ ((3 : ℝ) / 5) - 1) / 3 ^ 2 = 1 / 36 := by
  rw [lorentz_quotient_eq 5 3 (by norm_num) (by norm_num) (by norm_num)]
  norm_num

-- The quadratic quotient is even in observer speed, including negative nonzero speeds.
example (c v : ℝ) :
    (LorentzGroup.γ (-v / c) - 1) / (-v) ^ 2 =
      (LorentzGroup.γ (v / c) - 1) / v ^ 2 := by
  simp only [neg_div, LorentzGroup.γ_neg, neg_sq]

-- The coefficient is 1/50 when c = 5, not 1/25.
example : Tendsto (fun v : ℝ => (LorentzGroup.γ (v / 5) - 1) / v ^ 2)
    (𝓝[≠] 0) (𝓝 (1 / 50)) := by
  convert lorentz_quadratic_limit 5 (by norm_num) using 1
  norm_num

-- A full consistent model, with C = 7 and two distinct positive inertial masses.
-- The kinetic-energy functions are witnesses for the hypotheses, not production definitions.
example : (2 : ℝ) - 1 = 1 / 1 ^ 2 := by
  apply mass_loss_of_conservation 1 1 (Real.pi / 3) 2 1 2 1
    (fun v => 2 * LorentzGroup.γ (v / 1) + 7)
    (fun v => LorentzGroup.γ (v / 1) + 7)
    (fun v => 2 * (LorentzGroup.γ (v / 1) - 1))
    (fun v => LorentzGroup.γ (v / 1) - 1) (fun _ => 7)
    (by norm_num)
  · intro v _
    rw [opposite_pulses_sum]
    simp only [SpeedOfLight.val_one, div_one]
    ring
  · intro v _
    ring
  · intro v _
    ring
  · convert (lorentz_quadratic_limit 1 (by norm_num)).const_mul 2 using 1
    · ext v
      ring
    · norm_num
  · convert lorentz_quadratic_limit 1 (by norm_num) using 1
    norm_num


-- Non-unit-speed scaling at the headline: c = 2, L = 8, masses 5 and 3.
-- E₁ = 7 differs from m₁c² = 12, and post-emission kinetic energy is Newtonian.
example : (5 : ℝ) - 3 = 8 / 2 ^ 2 := by
  have hN : Tendsto (fun v : ℝ => ((3 / 2 : ℝ) * v ^ 2) / v ^ 2)
      (𝓝[≠] 0) (𝓝 (3 / 2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hn : v ≠ 0 := by simpa using hv
    field_simp
  have hR : Tendsto (fun v : ℝ => (8 * (LorentzGroup.γ (v / 2) - 1)) / v ^ 2)
      (𝓝[≠] 0) (𝓝 1) := by
    convert (lorentz_quadratic_limit 2 (by norm_num)).const_mul 8 using 1
    · ext v
      ring
    · norm_num
  apply mass_loss_of_conservation (⟨2, by norm_num⟩ : SpeedOfLight) 8 (Real.pi / 3)
    15 7 5 3
    (fun v => 15 + ((3 / 2 : ℝ) * v ^ 2 + 8 * (LorentzGroup.γ (v / 2) - 1)) + 7)
    (fun v => 7 + (3 / 2 : ℝ) * v ^ 2 + 7)
    (fun v => (3 / 2 : ℝ) * v ^ 2 + 8 * (LorentzGroup.γ (v / 2) - 1))
    (fun v => (3 / 2 : ℝ) * v ^ 2) (fun _ => 7) (by norm_num)
  · intro v _
    rw [opposite_pulses_sum]
    change 15 + ((3 / 2 : ℝ) * v ^ 2 + 8 * (LorentzGroup.γ (v / 2) - 1)) + 7 =
      (7 + (3 / 2 : ℝ) * v ^ 2 + 7) + 8 * LorentzGroup.γ (v / 2)
    ring
  · intro v _
    ring
  · intro v _
    ring
  · convert hN.add hR using 1
    · ext v
      ring
    · norm_num
  · exact hN

-- Totalized zero light speed: division sends every observer speed to beta = 0.
-- This arithmetic value has no physical boost interpretation.
private lemma gamma_at_zero_light_speed (v : ℝ) :
    LorentzGroup.γ (v / (0 : ℝ)) = 1 := by
  simp

-- At and beyond positive light speed, the totalized factor vanishes for either sign of v.
-- This characterizes the values mentioned in the docstrings, not physical boosts.
private lemma gamma_at_or_above_light_speed (c v : ℝ) (hc : 0 < c) (hvc : c ≤ |v|) :
    LorentzGroup.γ (v / c) = 0 := by
  have hb : 1 ≤ |v / c| := by
    rw [abs_div, abs_of_pos hc]
    exact (le_div_iff₀ hc).mpr (by simpa using hvc)
  have hs : 1 ≤ (v / c) ^ 2 := by
    by_contra hn
    exact (not_lt_of_ge hb) ((sq_lt_one_iff_abs_lt_one (v / c)).mp (lt_of_not_ge hn))
  have hr : 1 - (v / c) ^ 2 ≤ 0 := sub_nonpos.mpr hs
  simp [LorentzGroup.γ, Real.sqrt_eq_zero_of_nonpos hr]
