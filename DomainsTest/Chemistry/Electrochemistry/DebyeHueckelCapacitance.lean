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

-- A divalent cation and two monovalent anions give charge-square sum 6, not 2 or 3.
private theorem asymmetric_salt_length :
    debyeLength 6 2 3 2 1 (fun b : Bool ↦ if b then 2 else -1)
      (fun b ↦ if b then 1 else 2) = Real.sqrt (3 / 2) := by
  norm_num [debyeLength, Fintype.sum_bool]

private theorem zero_length_extension : diffusePotential 3 0 2 = 3 ∧ debyeCapacitance 8 0 = 0 := by
  simp [diffusePotential, debyeCapacitance]

end Domains.Chemistry.Electrochemistry.DebyeHueckelCapacitance
