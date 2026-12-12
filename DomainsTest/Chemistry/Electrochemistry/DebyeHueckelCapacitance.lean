/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance

/-! # Numerical checks for the linearized planar diffuse layer -/

@[expose] public section

namespace Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance

open MeasureTheory Set

-- A 1:1 electrolyte with opposite unit charge numbers and one ion of each species per salt unit.
private def valence (cation : Bool) : ℤ := if cation then 1 else -1

private theorem salt_is_electroneutral (c₀ : ℝ) : ∑ i : Bool, (valence i : ℝ) * c₀ = 0 := by
  simp [valence]

-- At x = ℓ = 2, the potential is 3/e and its curvature is 3/(4e).
private theorem curvature_at_one_length :
    HasDerivAt (deriv (diffusePotential 3 2)) (3 / 4 * Real.exp (-1)) 2 := by
  convert hasDerivAt_deriv_diffusePotential 3 2 2 using 1
  norm_num [diffusePotential]
  ring

private theorem flux_and_surface_charge :
    -(8 : ℝ) * deriv (diffusePotential 3 2) 0 = 12 ∧ surfaceChargeDensity 8 3 2 = 12 := by
  rw [surfaceChargeDensity_eq_flux]
  norm_num [surfaceChargeDensity]

private theorem diffuse_charge_opposes_electrode :
    (∫ x in Ici 0, diffuseChargeDensity 8 3 2 x) = -12 := by
  rw [integral_diffuseChargeDensity 8 3 (by norm_num)]
  norm_num [surfaceChargeDensity]

private theorem capacitance_at_negative_voltage :
    HasDerivAt (fun v ↦ surfaceChargeDensity 8 v 2) 4 (-3) ∧ debyeCapacitance 8 2 = 4 := by
  have hc : debyeCapacitance 8 2 = 4 := by norm_num [debyeCapacitance]
  exact ⟨hc ▸ hasDerivAt_surfaceChargeDensity 8 2 (-3), hc⟩

-- Evaluate the species sum itself, independently of the scaling lemmas. The lengths are 2 and 1,
-- and the corresponding capacitances are 4 and 8.
private theorem quadruple_bulk_concentration :
    let length := fun c ↦ debyeLength 8 1 1 1 c valence (fun _ ↦ 1)
    length 1 = 2 ∧ length 4 = length 1 / 2 ∧
      debyeCapacitance 8 (length 1) = 4 ∧
      debyeCapacitance 8 (length 4) = 2 * debyeCapacitance 8 (length 1) := by
  have hfour : Real.sqrt 4 = 2 :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 (by norm_num)
  norm_num [debyeLength, valence, Fintype.sum_bool, debyeCapacitance, hfour]

-- For the actual bounded 1:1 profile at ψD = 1/100, the species-level theorem gives diffuse
-- charge -1/25 and voltage derivative -4. Supply Poisson's density using a right derivative.
private theorem unit_salt_diffuse_layer :
    let φ := diffusePotential (1 / 100) 2
    (∫ x in Ici (0 : ℝ), -(8 : ℝ) * derivWithin (deriv φ) (Ici 0) x) = -(1 / 25) ∧
      HasDerivAt (fun v ↦ ∫ x in Ici 0, diffuseChargeDensity 8 v 2 x) (-4) (1 / 100) := by
  let φ := diffusePotential (1 / 100) 2
  have hℓ : debyeLength 8 1 1 1 1 valence (fun _ ↦ 1) = 2 := quadruple_bulk_concentration.1
  have h := debye_hueckel_capacitance_of_electrolyte
    (ε := 8) (kB := 1) (T := 1) (e := 1) (c₀ := 1) (z := valence) (ν := fun _ ↦ 1)
    (ψ := φ) (ψ' := deriv φ) (ρ := fun x ↦ -8 * derivWithin (deriv φ) (Ici 0) x)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun _ ↦ by norm_num)
    (by simpa using salt_is_electroneutral 1) (by norm_num [Fintype.sum_bool, valence])
    (diffusePotential_zero (1 / 100) 2)
    ⟨_, fun _ hx ↦ abs_diffusePotential_le _ (by norm_num : 0 < (2 : ℝ)) hx⟩
    (fun x _ ↦ (hasDerivAt_diffusePotential _ _ x).differentiableAt.hasDerivAt.hasDerivWithinAt)
    (fun x _ ↦ by rw [hℓ]; exact (hasDerivAt_deriv_diffusePotential _ _ x).hasDerivWithinAt)
    (fun _ _ ↦ rfl)
  have hq := h.2.2
  norm_num [hℓ, surfaceChargeDensity, debyeCapacitance] at hq ⊢
  exact hq

-- A divalent cation and two monovalent anions give charge-square sum 6, not 2 or 3.
private theorem asymmetric_salt_length :
    debyeLength 6 2 3 2 1 (fun b : Bool ↦ if b then 2 else -1)
      (fun b ↦ if b then 1 else 2) = Real.sqrt (3 / 2) := by
  norm_num [debyeLength, Fintype.sum_bool]

private theorem zero_length_extension : diffusePotential 3 0 2 = 3 ∧ debyeCapacitance 8 0 = 0 := by
  simp [diffusePotential, debyeCapacitance]

end Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance
