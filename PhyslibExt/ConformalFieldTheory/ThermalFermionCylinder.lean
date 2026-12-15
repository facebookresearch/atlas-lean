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

end ConformalFieldTheory.ThermalFermion
