/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.Thermodynamics.OpenControlVolume
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.NormNum
import PhyslibExt.FluidDynamics.PerfectGasPorts

/-!
# Tests for `PhyslibExt.Thermodynamics.OpenControlVolume`

Independent numerical balances and clients of the open first law, including the no-flow
case and the pressure correction to stored enthalpy.
-/

namespace PhyslibExtTest.Thermodynamics.OpenControlVolume

open ControlVolumes _root_.OpenControlVolume
open scoped BigOperators

/- Use the public port API at two calorically perfect-gas states with `γ = 2` and `R = 1`.
The expected enthalpies follow from `4 + 8 / 2 = 8` and `1 + 3 / 3 = 2`. -/
private lemma inlet_enthalpy : specificEnthalpy 4 8 2 = 8 := by
  have h := FluidDynamics.PerfectGasPorts.specificEnthalpy_perfectGas
    (γ := 2) (R := 1) (T := 4) (ρ := 2) (cv := 1) (cp := 2) (e := 4) (p := 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  exact h

private lemma outlet_enthalpy : specificEnthalpy 1 3 3 = 2 := by
  simpa only [mul_one] using
    FluidDynamics.PerfectGasPorts.specificEnthalpy_perfectGas
      (γ := 2) (R := 1) (T := 1) (ρ := 3) (cv := 1) (cp := 2) (e := 1) (p := 3)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private lemma shaft_out : ProcessPorts.workOut (-3) = 3 := by
  have h := (ProcessPorts.firstLaw_iff_workOut 0 3 (-3)).mp (by norm_num)
  exact (sub_eq_zero.mp h.symm).symm

/- Hand calculation: the inlet rate is `2 * (4 + 4 + 8 + 6) = 44`; the outlet is
`2 * (1 + 1 + 2 + 2) = 12`. With heat 5 in and shaft work 3 out, the storage rate is 34;
without heat it is 29. The stored-energy slopes are all nonzero. -/
private lemma storage_rate : HasDerivAt (fun t : ℝ => 16 * t + 11 * t + 7 * t) 34 0 := by
  have h := (((hasDerivAt_id' (0 : ℝ)).const_mul 16).add
    ((hasDerivAt_id' 0).const_mul 11)).add ((hasDerivAt_id' 0).const_mul 7)
  norm_num at h
  exact h

example :
    2 * (specificEnthalpy 4 8 2 + (4 : ℝ) ^ 2 / 2 + 2 * 3) -
      2 * (specificEnthalpy 1 3 3 + (2 : ℝ) ^ 2 / 2 + 2 * 1) + 5 - ProcessPorts.workOut (-3) =
        34 ∧
    2 * (specificEnthalpy 4 8 2 + (4 : ℝ) ^ 2 / 2 + 2 * 3) -
      2 * (specificEnthalpy 1 3 3 + (2 : ℝ) ^ 2 / 2 + 2 * 1) - ProcessPorts.workOut (-3) = 29 ∧
    HasDerivAt (fun t : ℝ => 16 * t + 11 * t + 7 * t) 34 0 := by
  refine ⟨?_, ?_, storage_rate⟩ <;> norm_num [inlet_enthalpy, outlet_enthalpy, shaft_out]

/- A steady, adiabatic nozzle with no shaft work: both streams carry 10 units per unit time.
Deleting the kinetic terms would instead predict six units of net inflow. -/
example :
    HasDerivAt (fun _ : ℝ => (0 : ℝ)) 0 0 ∧
    specificEnthalpy 4 8 2 + (2 : ℝ) ^ 2 / 2 - (specificEnthalpy 1 3 3 + (4 : ℝ) ^ 2 / 2) = 0 ∧
    specificEnthalpy 4 8 2 - specificEnthalpy 1 3 3 = 6 := by
  refine ⟨hasDerivAt_const 0 0, ?_, ?_⟩ <;> norm_num [inlet_enthalpy, outlet_enthalpy]

/- Both no-flow representations (no ports, and an existing port at zero mass flow) leave only
heat in minus shaft work out. -/
example :
    (∑ _i : Fin 0, (specificEnthalpy 4 8 2 + (4 : ℝ) ^ 2 / 2 + 2 * 3)) -
      (∑ _o : Fin 0, (specificEnthalpy 1 3 3 + (2 : ℝ) ^ 2 / 2 + 2 * 1)) + 5 -
      ProcessPorts.workOut (-3) = 2 ∧
    (0 : ℝ) * (specificEnthalpy 4 8 2 + (4 : ℝ) ^ 2 / 2 + 2 * 3) + 5 -
      ProcessPorts.workOut (-3) = 2 := by
  constructor <;> simp only [Fin.sum_univ_zero, sub_zero, zero_add, zero_mul, shaft_out] <;> norm_num

/- At volume 5, pressure `3t` adds slope 15 to `U = 2t`. Constant pressure adds no slope. -/
example :
    HasDerivAt (fun t : ℝ => (3 * t) * 5) 15 0 ∧
    HasDerivAt (fun t : ℝ => 2 * t + (3 * t) * 5) 17 0 ∧
    ¬ HasDerivAt (fun t : ℝ => 2 * t + (3 * t) * 5) 2 0 ∧
    HasDerivAt (fun t : ℝ => 2 * t + (3 : ℝ) * 5) 2 0 := by
  have hU : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul 2
  have hPV : HasDerivAt (fun t : ℝ => (3 * t) * 5) 15 0 := by
    convert ((hasDerivAt_id' (0 : ℝ)).const_mul 3).mul_const 5 using 1
    norm_num
  have hH : HasDerivAt (fun t : ℝ => 2 * t + (3 * t) * 5) 17 0 := by
    convert hU.add hPV using 1
    norm_num
  exact ⟨hPV, hH, fun h => (by norm_num : (17 : ℝ) ≠ 2) (hH.unique h), hU.add_const _⟩

/- Client: supply the ungrouped port balance and obtain the engineering enthalpy balance. -/
example : HasDerivAt (fun t : ℝ => 16 * t + 11 * t + 7 * t)
    (2 * (specificEnthalpy 4 8 2 + (4 : ℝ) ^ 2 / 2 + 2 * 3) -
      2 * (specificEnthalpy 1 3 3 + (2 : ℝ) ^ 2 / 2 + 2 * 1) + 5 - ProcessPorts.workOut (-3)) 0 := by
  have h := open_first_law (ι := Fin 1) (ο := Fin 1)
    (mi := fun _ => 2) (ei := fun _ => 4) (pi := fun _ => 8) (ρi := fun _ => 2)
    (vi := fun _ => 4) (zi := fun _ => 3)
    (mo := fun _ => 2) (eo := fun _ => 1) (po := fun _ => 3) (ρo := fun _ => 3)
    (vo := fun _ => 2) (zo := fun _ => 1) (g := 2) (Q := 5) (w := -3) (t := 0)
    (U := fun t => 16 * t) (K := fun t => 11 * t) (Φ := fun t => 7 * t)
    (by intro; norm_num) (by intro; norm_num) (by intro; norm_num) (by intro; norm_num) (by
      convert storage_rate using 1
      norm_num [Fin.sum_univ_one, portEnergyRate_eq_massFlow two_ne_zero,
        portEnergyRate_eq_massFlow (by norm_num : (3 : ℝ) ≠ 0), dotProduct,
        inlet_enthalpy, outlet_enthalpy])
  simpa only [Fin.sum_univ_one] using h.1

/- Client: when both port families are empty, extract the no-flow result and use the same
first-law theorem to compute the stored-enthalpy derivative at fixed volume and changing pressure. -/
example :
    HasDerivAt (fun t : ℝ => 2 * t) (5 - ProcessPorts.workOut (-3)) 0 ∧
    HasDerivAt (fun t : ℝ => 2 * t + (3 * t) * 5) 17 0 ∧
    ¬ HasDerivAt (fun t : ℝ => 2 * t + (3 * t) * 5) 2 0 := by
  have hU : HasDerivAt (fun t : ℝ => 2 * t) 2 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul 2
  have balance := open_first_law (ι := Fin 0) (ο := Fin 0)
    (mi := Fin.elim0) (ei := Fin.elim0) (pi := Fin.elim0) (ρi := Fin.elim0)
    (vi := Fin.elim0) (zi := Fin.elim0)
    (mo := Fin.elim0) (eo := Fin.elim0) (po := Fin.elim0) (ρo := Fin.elim0)
    (vo := Fin.elim0) (zo := Fin.elim0) (g := 0) (Q := 5) (w := -3) (t := 0)
    (U := fun t => 2 * t) (K := fun _ => 0) (Φ := fun _ => 0)
    (fun i => Fin.elim0 i) (fun o => Fin.elim0 o)
    (fun i => Fin.elim0 i) (fun o => Fin.elim0 o) (by
      simp only [Fin.sum_univ_zero, sub_zero, zero_add, add_zero]
      convert hU using 1
      norm_num)
  obtain ⟨_, _, hNoFlow, _, hEnthalpy, hFixed⟩ := balance
  have hP : HasDerivAt (fun t : ℝ => 3 * t) 3 0 := by
    simpa only [mul_one] using (hasDerivAt_id' (0 : ℝ)).const_mul 3
  have hPV := (hFixed (V := 5) (by norm_num) hP).1
  obtain ⟨hH, hMatches⟩ := hEnthalpy (V := fun _ => 5) hU hPV
  refine ⟨?_, ?_, ?_⟩
  · simpa only [add_zero] using hNoFlow (fun i => Fin.elim0 i) (fun o => Fin.elim0 o)
  · convert hH using 1
    norm_num
  · intro h
    have hzero := hMatches.mp h
    norm_num at hzero

end PhyslibExtTest.Thermodynamics.OpenControlVolume
