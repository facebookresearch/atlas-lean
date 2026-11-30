/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

/-!
# Constant coefficients in Deligne lattice coordinates

On the image of the power-series lattice in the meromorphic connection space, the constant
Laurent coefficient, expressed in the chosen coordinates, is the power-series constant
coefficient in each coordinate.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension

open CategoryTheory MathlibExt.Geometry.RationalHodgeStructures

/-- **Constant coefficients of regular lattice vectors.** After embedding a vector of power
series into Laurent series, its constant coefficient in the chosen coordinates is the
coordinatewise power-series constant coefficient. -/
theorem constantCoefficient_latticeEmbedding_apply {V : ModuleCat.{0} ℚ}
    (C : RationalComplexification V) {r : ℕ}
    (e : C.complexSpace ≃ₗ[ℂ] EuclideanSpace ℂ (Fin r))
    (q : Fin r → LocalPowerSeries) (i : Fin r) :
    e (constantCoefficient C e (latticeEmbedding r q)) i = PowerSeries.constantCoeff (q i) := by
  simp only [constantCoefficient, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.apply_symm_apply]
  change ((q i : LaurentSeries ℂ)).coeff 0 = _
  simpa only [Int.natCast_zero, PowerSeries.coeff_zero_eq_constantCoeff_apply] using
    LaurentSeries.coeff_coe_powerSeries (q i) 0

end MathlibExt.AlgebraicGeometry.HodgeModuleCurveExtension
