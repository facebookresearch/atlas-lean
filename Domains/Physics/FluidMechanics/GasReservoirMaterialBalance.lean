/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Order.Interval.Set.Basic
public import PhyslibExt.Engineering.Resource.PorousStorage

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Gas reservoir material balance

For an isothermal gas reservoir with fixed pore volume, we use the phase-inventory
API of `Engineering.Resource.PorousStorage`. In the chosen units the initial pore
volume is `G`, and water influx `We` displaces the fraction `We / G` of it. The
inventory takes pore volume directly (the volume factor is `1 * G`) and indexes
only the gas phase. The relative gas density is the ratio of current to initial
`p / z`. The balance assumes that the gas left after cumulative production equals
its current phase inventory. No equation of state for `z` or water influx law is
assumed.

## References

- T.A. Blasingame, *Gas Material Balance*, PETE 613 (2005A), Lecture 05,
  Texas A&M University, slide 5 (“Dry Gas” Material Balance) and slide 7
  (“Water Influx” Material Balance), in units absorbing the factor `Bw / Bgi`
  into the displaced volume `We`.
  <https://blasingame.engr.tamu.edu/z_zCourse_Archive/P613_05A/z_Ted/P613_05A_Lec_05_Gas_Mat_Balance_(050204).pdf>
- ATLAS's “Gas reservoir material balance” roadmap page gives the two-history witness.
-/

namespace Engineering.Resource.ReservoirBalance

open Engineering.Resource.PorousStorage (poreInventory)

/-- **Gas reservoir material balance.** For initial pressure `pᵢ > 0` and a gas
 deviation factor `z` positive at `pᵢ` and `p`, let `R = (p / z p) / (pᵢ / z pᵢ)`.
 In an isothermal model with fixed pore volume equal to the initial gas in place
 `G` in the chosen units, let `0 ≤ We < G` and suppose the remaining gas `G - Gp`
 equals the phase inventory with relative density `R` and gas saturation
 `1 - We / G`. Then `Gp = G * (1 - R) + R * We`, reducing to `G * (1 - R)` when
 `We = 0`. The hypotheses exclude zero denominators in the pressure ratio and
 gas saturation.

 The same pressure history `p(t) = 1 / (1 + t)` (with `p(0) = 1` and `z = 1`, so
 `R(t) = p(t)`) and production history `Gp(t) = t / (1 + t)` fit both `G = 1`,
 `We = 0` and the distinct `G = 3 / 4`, `We = t / 4`, for every `t ∈ [0, 1]`.
 Both have nonnegative influx and strictly positive gas-filled volume. Thus
 these observations do not identify `G` in this model; no claim is made about
 other histories or about an equation of state for `z`.

 Source: T.A. Blasingame, *Gas Material Balance*, PETE 613 (2005A), Lecture 05,
 Texas A&M University, slide 5 (dry gas) and slide 7 (water influx, with `Bw / Bgi`
 absorbed into `We`). The witness is from the ATLAS roadmap. -/
public theorem gas_reservoir_material_balance :
    let ratio (p pᵢ : ℝ) (z : ℝ → ℝ) := (p / z p) / (pᵢ / z pᵢ)
    let Balance (R G Gp We : ℝ) :=
      0 ≤ We ∧ We < G ∧
        G - Gp = poreInventory 1 G (fun _ : Unit ↦ 1 - We / G) (fun _ ↦ R) ()
    (∀ {p pᵢ G Gp We : ℝ} {z : ℝ → ℝ}, 0 < pᵢ → 0 < z pᵢ → 0 < z p →
      Balance (ratio p pᵢ z) G Gp We →
        Gp = G * (1 - ratio p pᵢ z) + ratio p pᵢ z * We ∧
          (We = 0 → Gp = G * (1 - ratio p pᵢ z))) ∧
    (let pressure (t : ℝ) := 1 / (1 + t)
     let produced (t : ℝ) := t / (1 + t)
     pressure 0 = 1 ∧ (1 : ℝ) ≠ 3 / 4 ∧
       ∀ t ∈ Set.Icc (0 : ℝ) 1,
         ratio (pressure t) (pressure 0) (fun _ ↦ 1) = pressure t ∧
           Balance (pressure t) 1 (produced t) 0 ∧
           Balance (pressure t) (3 / 4) (produced t) (t / 4)) := by
  dsimp only
  have inventory (R G We : ℝ) (hG : G ≠ 0) :
      poreInventory 1 G (fun _ : Unit ↦ 1 - We / G) (fun _ ↦ R) () = R * (G - We) := by
    rw [poreInventory]
    field_simp
  constructor
  · intro p pᵢ G Gp We z _hpᵢ _hzᵢ _hz ⟨hWe, hvol, hbalance⟩
    rw [inventory _ _ _ (hWe.trans_lt hvol).ne'] at hbalance
    have hprod : Gp = G * (1 - (p / z p) / (pᵢ / z pᵢ)) +
        (p / z p) / (pᵢ / z pᵢ) * We := by
      linear_combination -hbalance
    exact ⟨hprod, fun hzero ↦ by simpa only [hzero, mul_zero, add_zero] using hprod⟩
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro t ht
    have hden : 1 + t ≠ 0 := (add_pos_of_pos_of_nonneg zero_lt_one ht.1).ne'
    have hWe : 0 ≤ t / 4 := div_nonneg ht.1 (by norm_num)
    have hvol : t / 4 < (3 : ℝ) / 4 := (div_lt_div_iff_of_pos_right (by norm_num)).2
      (ht.2.trans_lt (by norm_num))
    refine ⟨by simp, ⟨le_rfl, zero_lt_one, ?_⟩, ⟨hWe, hvol, ?_⟩⟩
    · rw [inventory _ _ _ one_ne_zero]
      field_simp
      ring
    · rw [inventory _ _ _ (by norm_num)]
      field_simp
      ring

end Engineering.Resource.ReservoirBalance
