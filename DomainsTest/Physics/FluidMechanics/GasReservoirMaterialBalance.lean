/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Physics.FluidMechanics.GasReservoirMaterialBalance
import Mathlib.Tactic.NormNum

/-!
# Gas reservoir material-balance checks

Check remaining inventories and the two coincident observations by hand, then
exercise the public balance theorem at pressures with different deviation factors.
-/

open Engineering.Resource.PorousStorage (poreInventory sum_poreInventory)
open Engineering.Resource.ReservoirBalance (gas_reservoir_material_balance)

-- The finite-phase inventory law specialized to the one tracked phase.
private theorem single_inventory (G S R : ℝ) :
    poreInventory 1 G (fun _ : Unit ↦ S) (fun _ ↦ R) () = G * (S * R) := by
  simpa [Finset.sum_const] using
    (sum_poreInventory (ι := Unit) 1 G (fun _ ↦ S) (fun _ ↦ R))

-- At t = 0: R = 1, production and influx are zero, and both inventories are full.
example : (1 : ℝ) / (1 + 0) = 1 ∧ 0 / (1 + (0 : ℝ)) = 0 := by norm_num

example :
    poreInventory 1 1 (fun _ : Unit ↦ 1 - 0 / 1) (fun _ ↦ 1) () = 1 ∧
      poreInventory 1 (3 / 4) (fun _ : Unit ↦ 1 - 0 / (3 / 4)) (fun _ ↦ 1) () = 3 / 4 := by
  norm_num [single_inventory]

-- At t = 1: R = 1/2 and both have produced 1/2. The second has 1/2 unit of
-- gas-filled pore volume left: at half density its remaining gas is 1/4.
example : (1 : ℝ) / (1 + 1) = 1 / 2 ∧ 1 / (1 + (1 : ℝ)) = 1 / 2 := by norm_num

example :
    poreInventory 1 1 (fun _ : Unit ↦ 1 - 0 / 1) (fun _ ↦ 1 / 2) () = 1 / 2 ∧
      poreInventory 1 (3 / 4) (fun _ : Unit ↦ 1 - (1 / 4) / (3 / 4))
        (fun _ ↦ 1 / 2) () = 1 / 4 := by
  norm_num [single_inventory]

-- At both endpoints the volumes are positive and the original gas amounts differ.
example : (1 : ℝ) ≠ 3 / 4 ∧ 0 < (1 : ℝ) - 0 ∧
    0 < (3 : ℝ) / 4 - 0 ∧ 0 < (3 : ℝ) / 4 - 1 / 4 := by norm_num

-- At p = 4 with z = 2, compared with pᵢ = 12 with zᵢ = 3, the ratio is 1/2.
-- For G = 6, dry production is 3; after 2 units of influx, production is 4.
example :
    let R := ((4 : ℝ) / 2) / (12 / 3)
    R = 1 / 2 ∧
      6 - poreInventory 1 6 (fun _ : Unit ↦ 1 - 0 / 6) (fun _ ↦ R) () = 3 ∧
      6 - poreInventory 1 6 (fun _ : Unit ↦ 1 - 2 / 6) (fun _ ↦ R) () = 4 := by
  norm_num [single_inventory]

-- Client: use measured inventories with both nonzero and zero influx.
example {wet dry : ℝ} (hwet : 6 - wet = 2) (hdry : 6 - dry = 3) :
    wet = 4 ∧ dry = 3 := by
  let z (p : ℝ) : ℝ := if p = 4 then 2 else 3
  have hprod {Gp We : ℝ} := gas_reservoir_material_balance.1 (p := 4) (pᵢ := 12) (G := 6)
    (Gp := Gp) (We := We) (z := z) (by norm_num) (by norm_num [z]) (by norm_num [z])
  have hw := hprod (Gp := wet) (We := 2)
    ⟨by norm_num, by norm_num, by rw [hwet, single_inventory]; norm_num [z]⟩
  have hd := hprod (Gp := dry) (We := 0)
    ⟨by norm_num, by norm_num, by rw [hdry, single_inventory]; norm_num [z]⟩
  constructor
  · have h := hw.1
    norm_num [z] at h
    exact h
  · have h := hd.2 rfl
    norm_num [z] at h
    exact h

-- Client: both endpoint fits predict the same production, with nonzero influx in the second.
example :
    1 - 1 / 2 = poreInventory 1 1 (fun _ : Unit ↦ 1 - 0 / 1) (fun _ ↦ 1 / 2) () ∧
      (3 : ℝ) / 4 - 1 / 2 = poreInventory 1 (3 / 4)
        (fun _ : Unit ↦ 1 - (1 / 4) / (3 / 4)) (fun _ ↦ 1 / 2) () := by
  have h := gas_reservoir_material_balance.2.2.2 1 (by norm_num [Set.mem_Icc])
  have htwo : (1 : ℝ) + 1 = 2 := by norm_num
  simpa only [htwo] using And.intro h.2.1.2.2 h.2.2.2.2
