/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import PhyslibExt.ConformalFieldTheory.ThermalFermionCylinder
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Diagnostics for the specified thermal cylinder map and fermion kernel. -/

open ConformalFieldTheory.ThermalFermion
open Filter
open scoped Topology

private lemma unit_scale : thermalScale (2 * Real.pi) = 1 :=
  div_self (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos))

private lemma exp_log_two : Complex.exp (Real.log (2 : ℝ) : ℂ) = 2 := by
  rw [← Complex.ofReal_exp, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  norm_num

private lemma half_two_log : ((2 * Real.log (2 : ℝ) : ℝ) : ℂ) / 2 = Real.log (2 : ℝ) := by
  push_cast
  ring

private lemma twice_log : ((2 * Real.log (2 : ℝ) : ℝ) : ℂ) =
    (Real.log (2 : ℝ) : ℂ) + Real.log (2 : ℝ) := by
  push_cast
  ring

-- Circumference 2π gives the actual unit-scale coordinate derivative at the origin.
example : deriv (cylinderCoordinate (2 * Real.pi)) 0 = (1 : ℂ) := by
  rw [deriv_cylinderCoordinate]
  norm_num [cylinderCoordinate, unit_scale]

-- The half-weight factor at plane coordinate 4 is 2.
example : halfJacobian (2 * Real.pi) ((2 * Real.log (2 : ℝ) : ℝ) : ℂ) = 2 := by
  simp only [halfJacobian, unit_scale, Real.sqrt_one, Complex.ofReal_one, one_mul]
  rw [half_two_log, exp_log_two]

private lemma separated_pair :
    thermalContraction (2 * Real.pi) ((2 * Real.log (2 : ℝ) : ℝ) : ℂ) 0 = (2 / 3 : ℂ) := by
  rw [thermalContraction_eq_exp (mul_pos (by norm_num) Real.pi_pos)]
  simp only [unit_scale, Complex.ofReal_one, one_mul, add_zero, mul_zero, Complex.exp_zero]
  rw [half_two_log, twice_log, Complex.exp_add]
  simp only [exp_log_two]
  norm_num

-- This separated value fixes the normalization independently of the hyperbolic expression.
example : thermalContraction (2 * Real.pi) ((2 * Real.log (2 : ℝ) : ℝ) : ℂ) 0 =
    (2 / 3 : ℂ) := separated_pair

-- An imaginary-time period gives a minus sign at the same nonzero correlator.
example : thermalContraction (2 * Real.pi)
    (((2 * Real.log (2 : ℝ) : ℝ) : ℂ) + (2 * Real.pi : ℝ) * Complex.I) 0 =
    (-2 / 3 : ℂ) := by
  rw [thermalContraction_antiperiodic
    (mul_ne_zero (by norm_num) (ne_of_gt Real.pi_pos)), separated_pair]
  ring

-- The zero-temperature theorem includes a genuinely complex separated pair.
example : Tendsto (fun β : ℝ => thermalContraction β Complex.I 0) atTop
    (𝓝 (Complex.I⁻¹)) := by
  simpa only [sub_zero] using
    thermalContraction_zero_temperature (z := Complex.I) (w := 0) Complex.I_ne_zero

-- The positive separated kernel has the unit-scale exponential decay with prefactor one.
example : Tendsto (fun x : ℝ => Real.exp (x / 2) * equalTimeContraction (2 * Real.pi) x)
    atTop (𝓝 1) := by
  simpa only [unit_scale, one_mul] using
    equalTimeContraction_long_distance (β := 2 * Real.pi)
      (mul_pos (by norm_num : (0 : ℝ) < 2) Real.pi_pos)

#print axioms ConformalFieldTheory.ThermalFermion.hasDerivAt_cylinderCoordinate
#print axioms ConformalFieldTheory.ThermalFermion.deriv_cylinderCoordinate
#print axioms ConformalFieldTheory.ThermalFermion.halfJacobian_sq
#print axioms ConformalFieldTheory.ThermalFermion.cylinderCoordinate_periodic
#print axioms ConformalFieldTheory.ThermalFermion.halfJacobian_antiperiodic
#print axioms ConformalFieldTheory.ThermalFermion.thermalContraction_antiperiodic
#print axioms ConformalFieldTheory.ThermalFermion.thermalContraction_eq_sinh
#print axioms ConformalFieldTheory.ThermalFermion.thermalContraction_eq_exp
#print axioms ConformalFieldTheory.ThermalFermion.thermalContraction_zero_temperature
#print axioms ConformalFieldTheory.ThermalFermion.equalTimeContraction_eq_exp
#print axioms ConformalFieldTheory.ThermalFermion.equalTimeContraction_pos
#print axioms ConformalFieldTheory.ThermalFermion.equalTimeContraction_long_distance
