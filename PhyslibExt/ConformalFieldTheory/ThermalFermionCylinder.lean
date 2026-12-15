/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The thermal fermion cylinder kernel

The prescribed plane fermion kernel pulled back by the exponential coordinate map.

## i. Overview

The Euclidean cylinder has imaginary-time period `β > 0`, with velocity, ħ and k_B
equal to one. Its coordinate map is `f(z) = exp(2πz/β)`. The chosen half-Jacobian is
`√(2π/β) exp(πz/β)`, rather than a pointwise principal square root of `f'(z)`.
Pull back the positive plane fermion contraction by these two half-Jacobians.
The intended results identify the actual coordinate derivative, hyperbolic kernel,
imaginary-time antiperiodicity and analytic limits.

This is an explicit analytic-kernel model. A thermal trace, full KMS state and
lattice-to-CFT convergence require separate constructions. The circumference `β`
is not the off-critical temperature parameter of the two-dimensional classical
Ising lattice. An energy-field operator correlator also needs a specific two-chiral
vacuum model; this module's claim concerns the fermion kernel.

## ii. Key results

The exponential map, half-Jacobian and specified pulled-back kernel are defined here.
Their derivative, boundary-condition and limit proofs are in progress.

## iii. Table of contents

* A. The specified cylinder map and fermion kernel.

## iv. References

* [P. Ginsparg, *Applied Conformal Field Theory*
  (§3.2, p. 30; §7.1, (7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. His negative
  plane kernel becomes the positive kernel used here under `χ = iψ`.

Related work credits the LeanVOA project of Fedor K. Popov and Leonardo Rastelli,
including the free-fermion CAR/locality development in `VOA/Examples/FreeFermion.lean`
at commit `b38cd3d8adb991088a070cd1621d0fb2a6f0eee3`. No LeanVOA code is copied here.
-/

@[expose] public section

namespace ConformalFieldTheory.ThermalFermion

open Filter
open scoped Topology

/-! ## A. The specified cylinder map and fermion kernel -/

/-- The inverse length scale for a thermal cylinder of circumference `β`. -/
noncomputable def thermalScale (β : ℝ) : ℝ := 2 * Real.pi / β

/-- The exponential map from the Euclidean cylinder to the punctured plane. -/
noncomputable def cylinderCoordinate (β : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((thermalScale β : ℂ) * z)

/-- The continuous half-weight factor specified by the primary-field pullback. -/
noncomputable def halfJacobian (β : ℝ) (z : ℂ) : ℂ :=
  (Real.sqrt (thermalScale β) : ℂ) * Complex.exp ((thermalScale β : ℂ) * z / 2)

/-- The prescribed plane fermion contraction pulled back by the two half-Jacobians. -/
noncomputable def thermalContraction (β : ℝ) (z w : ℂ) : ℂ :=
  halfJacobian β z * halfJacobian β w *
    (cylinderCoordinate β z - cylinderCoordinate β w)⁻¹

/-! ## B. The actual Jacobian and fermion boundary condition -/

private lemma thermalScale_pos {β : ℝ} (hβ : 0 < β) : 0 < thermalScale β :=
  div_pos (mul_pos (by norm_num) Real.pi_pos) hβ

/-- The actual complex derivative of the specified exponential coordinate map. -/
lemma hasDerivAt_cylinderCoordinate (β : ℝ) (z : ℂ) :
    HasDerivAt (cylinderCoordinate β) ((thermalScale β : ℂ) * cylinderCoordinate β z) z := by
  have h := ((hasDerivAt_id z).const_mul (thermalScale β : ℂ)).cexp
  change HasDerivAt (cylinderCoordinate β) _ z at h
  refine h.congr_deriv ?_
  simp only [cylinderCoordinate, mul_one, mul_comm]

/-- The coordinate `deriv` is determined by the actual derivative theorem. -/
lemma deriv_cylinderCoordinate (β : ℝ) (z : ℂ) :
    deriv (cylinderCoordinate β) z = (thermalScale β : ℂ) * cylinderCoordinate β z :=
  (hasDerivAt_cylinderCoordinate β z).deriv

/-- The prescribed half-weight factor squares to the actual coordinate derivative.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§7.1, (7.1), p. 81)][ginsparg1988appliedcft]. -/
theorem halfJacobian_sq {β : ℝ} (hβ : 0 < β) (z : ℂ) :
    halfJacobian β z ^ 2 = deriv (cylinderCoordinate β) z := by
  rw [deriv_cylinderCoordinate]
  dsimp [halfJacobian, cylinderCoordinate]
  rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt (thermalScale_pos hβ).le,
    ← Complex.exp_nat_mul]
  congr 2
  ring

private lemma thermalScale_mul_period {β : ℝ} (hβ : β ≠ 0) :
    (thermalScale β : ℂ) * (β : ℂ) = 2 * Real.pi := by
  rw [thermalScale]
  push_cast
  field_simp [hβ]

/-- The coordinate map has the imaginary-time period of the cylinder. -/
lemma cylinderCoordinate_periodic {β : ℝ} (hβ : β ≠ 0) (z : ℂ) :
    cylinderCoordinate β (z + β * Complex.I) = cylinderCoordinate β z := by
  have hperiod := thermalScale_mul_period hβ
  dsimp [cylinderCoordinate]
  rw [mul_add, ← mul_assoc, hperiod, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

/-- A fermion half-Jacobian changes sign after one imaginary-time period. -/
lemma halfJacobian_antiperiodic {β : ℝ} (hβ : β ≠ 0) (z : ℂ) :
    halfJacobian β (z + β * Complex.I) = -halfJacobian β z := by
  have hperiod := thermalScale_mul_period hβ
  have hsplit : (thermalScale β : ℂ) * (z + β * Complex.I) / 2 =
      (thermalScale β : ℂ) * z / 2 + Real.pi * Complex.I := by
    rw [mul_add, ← mul_assoc, hperiod]
    ring
  dsimp [halfJacobian]
  rw [hsplit, Complex.exp_add, Complex.exp_pi_mul_I]
  ring

/-- The pulled-back fermion kernel is antiperiodic in the first imaginary-time coordinate.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§7.1, (7.1)–(7.3), p. 81)][ginsparg1988appliedcft]. -/
theorem thermalContraction_antiperiodic {β : ℝ} (hβ : β ≠ 0) (z w : ℂ) :
    thermalContraction β (z + β * Complex.I) w = -thermalContraction β z w := by
  rw [thermalContraction, cylinderCoordinate_periodic hβ, halfJacobian_antiperiodic hβ]
  simp only [thermalContraction, neg_mul]

private lemma coordinate_difference (β : ℝ) (z w : ℂ) :
    cylinderCoordinate β z - cylinderCoordinate β w =
      (Complex.exp ((thermalScale β : ℂ) * z / 2) *
        Complex.exp ((thermalScale β : ℂ) * w / 2)) *
        (2 * Complex.sinh ((thermalScale β : ℂ) * (z - w) / 2)) := by
  rw [Complex.two_sinh, mul_sub]
  simp only [← Complex.exp_add]
  dsimp [cylinderCoordinate]
  congr 1 <;> congr 1 <;> ring

/-- The pulled-back plane kernel is the thermal hyperbolic fermion kernel.

The identity also respects the totalized value at poles; physical separated-point
correlators use noncoincident images.

Source: [P. Ginsparg, *Applied Conformal Field Theory*
(§3.2, p. 30; §7.1, (7.1), p. 81)][ginsparg1988appliedcft]. -/
theorem thermalContraction_eq_sinh {β : ℝ} (hβ : 0 < β) (z w : ℂ) :
    thermalContraction β z w = (thermalScale β : ℂ) /
      (2 * Complex.sinh ((thermalScale β : ℂ) * (z - w) / 2)) := by
  let c := Complex.exp ((thermalScale β : ℂ) * z / 2) *
    Complex.exp ((thermalScale β : ℂ) * w / 2)
  have hc : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  have hnum : halfJacobian β z * halfJacobian β w = c * (thermalScale β : ℂ) := by
    dsimp [halfJacobian, c]
    calc
      _ = (Complex.exp ((thermalScale β : ℂ) * z / 2) *
          Complex.exp ((thermalScale β : ℂ) * w / 2)) *
          (Real.sqrt (thermalScale β) : ℂ) ^ 2 := by ring
      _ = _ := by rw [← Complex.ofReal_pow, Real.sq_sqrt (thermalScale_pos hβ).le]
  rw [thermalContraction, hnum, coordinate_difference, ← div_eq_mul_inv]
  exact mul_div_mul_left _ _ hc

end ConformalFieldTheory.ThermalFermion
