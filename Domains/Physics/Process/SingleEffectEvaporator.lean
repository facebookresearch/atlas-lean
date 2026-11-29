/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Thermodynamics.ExergyAndLosses

import Domains.Chemistry.MineralProcessing.TwoProductFormula
import Mathlib.Tactic.Linarith
import PhyslibExt.Thermodynamics.SteadyEnergyPorts

/-!
# Single-effect evaporator

Specialize the two-product mass balance to solids-free vapour and the steady open-system energy
balance to one feed, one liquid product, one vapour outlet, and heat supplied by condensing
steam. The model neglects heat loss, shaft work, kinetic and potential energy changes, and
boiling-point elevation. A constant feed heat capacity gives the sensible duty. All rates use
the same time basis and consistent units.

## References

- NPTEL, *Design of Evaporator*, course 103103027, Module 3, Lecture 2, §4 (steam economy).
  <https://archive.nptel.ac.in/content/storage2/courses/103103027/module3/lec2/3.html>
- The same module, Lecture 3, §7.1 (single-effect material and enthalpy balances).
  <https://archive.nptel.ac.in/content/storage2/courses/103103027/module3/lec3/1.html>
-/

namespace Engineering.Process.Evaporation

open ExergyAndLosses (energyResidual energyResidual_single_inlet_two_outlets)
open Domains.Chemistry.MineralProcessing.TwoProductFormula (two_product_formula)

/-- **Single-effect evaporator.** Let `F > 0` be the feed mass flow, `P` the liquid product flow,
and `V` the solids-free vapour flow. For solids mass fractions `0 < xF ≤ xP ≤ 1`, total mass
and solids conservation (`F = P + V`, `F * xF = P * xP`) give `P = F * xF / xP` and
`V = F * (1 - xF / xP)`. Vapour flow is positive if `xF < xP` and zero if `xF = xP`,
without assuming the energy balance.

Let `S` be the steam flow, `Ls, Lv > 0` the condensation and vaporization latent heats,
`cp ≥ 0` the constant feed heat capacity, and `TF ≤ Tb` the feed and boiling temperatures.
Use heat input `S * Ls`, zero shaft work, and specific stream energies `-cp * (Tb - TF)`, `0`,
and `Lv` for feed, product and vapour, respectively. This takes the liquid at boiling as the
zero enthalpy reference and neglects heat loss, kinetic and potential energy changes, and
boiling-point elevation. The steady first law is equivalent to
`S * Ls = V * Lv + F * cp * (Tb - TF)`. Under this balance the steam flow is determined by
division by `Ls` and is positive if `xF < xP`; when `S > 0`, the steam economy `V / S` is at
most `Ls / Lv`. No economy is asserted at zero steam flow.

Source: NPTEL, *Design of Evaporator*, Module 3, Lecture 2, §4 (economy) and Lecture 3,
§7.1 (single-effect balances). The constant-heat-capacity, zero-elevation specialization and
its economy bound are derived here. -/
public theorem single_effect_evaporator {F P V S xF xP Ls Lv cp Tb TF : ℝ}
    (hF : 0 < F) (hxF : 0 < xF) (hxFP : xF ≤ xP) (hxP₁ : xP ≤ 1)
    (hLs : 0 < Ls) (hLv : 0 < Lv) (hcp : 0 ≤ cp) (hT : TF ≤ Tb)
    (hmass : F = P + V) (hsolids : F * xF = P * xP) :
    let energyBalanced := energyResidual (fun _ : Fin 1 => S * Ls) 0
      (fun _ : Fin 1 => F) (fun _ : Fin 1 => -cp * (Tb - TF))
      (fun i : Fin 2 => if i = 0 then P else V) (fun i : Fin 2 => if i = 0 then 0 else Lv) = 0
    P = F * xF / xP ∧ V = F * (1 - xF / xP) ∧ (xF < xP → 0 < V) ∧ (xF = xP → V = 0) ∧
      (energyBalanced ↔ S * Ls = V * Lv + F * cp * (Tb - TF)) ∧
      (energyBalanced → S = (V * Lv + F * cp * (Tb - TF)) / Ls ∧
        (xF < xP → 0 < S) ∧ (0 < S → V / S ≤ Ls / Lv)) := by
  intro energyBalanced
  have hxP := hxF.trans_le hxFP
  have hP : 0 ≤ P := (mul_le_mul_iff_of_pos_right hxP).mp <| by
    rw [zero_mul, ← hsolids]
    exact mul_nonneg hF.le hxF.le
  have hPF : P ≤ F := (mul_le_mul_iff_of_pos_right hxP).mp <| by
    rw [← hsolids]
    exact mul_le_mul_of_nonneg_left hxFP hF.le
  have hV : 0 ≤ V := by linarith only [hmass, hPF]
  obtain ⟨_, _, hsplit, _⟩ := two_product_formula F P V xF xP 0 hF hP hV
    ⟨hxF.le, hxFP.trans hxP₁⟩ ⟨hxP.le, hxP₁⟩ ⟨le_rfl, zero_le_one⟩ hmass
    (by simpa only [mul_zero, add_zero] using hsolids)
  have hproduct : P = F * xF / xP := by
    have hyield := (hsplit hxP.ne').1
    rw [sub_zero, sub_zero] at hyield
    rw [mul_div_assoc, mul_comm F (xF / xP)]
    exact (div_eq_iff hF.ne').mp hyield
  have hvapour : V = F * (1 - xF / xP) := by
    rw [mul_sub, mul_one, ← mul_div_assoc, ← hproduct, hmass, add_sub_cancel_left]
  have hvapour_pos (hlt : xF < xP) : 0 < V := by
    rw [hvapour]
    exact mul_pos hF (sub_pos.mpr ((div_lt_one hxP).2 hlt))
  have hheat : energyBalanced ↔ S * Ls = V * Lv + F * cp * (Tb - TF) := by
    simp only [energyBalanced, energyResidual_single_inlet_two_outlets, mul_zero, zero_add]
    constructor <;> intro h <;> linarith only [h]
  refine ⟨hproduct, hvapour, hvapour_pos, ?_, hheat, ?_⟩
  · intro heq
    rw [hvapour, heq, div_self hxP.ne', sub_self, mul_zero]
  · intro hbalance
    have hduty := hheat.mp hbalance
    have hsteam := (eq_div_iff hLs.ne').2 hduty
    have hsensible : 0 ≤ F * cp * (Tb - TF) :=
      mul_nonneg (mul_nonneg hF.le hcp) (sub_nonneg.mpr hT)
    refine ⟨hsteam, ?_, ?_⟩
    · intro hlt
      rw [hsteam]
      exact div_pos (add_pos_of_pos_of_nonneg (mul_pos (hvapour_pos hlt) hLv) hsensible) hLs
    · intro hspos
      apply (div_le_div_iff₀ hspos hLv).2
      rw [mul_comm Ls S, hduty]
      exact le_add_of_nonneg_right hsensible

end Engineering.Process.Evaporation
