/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Defs

/-! # Surface excess amount adsorbed -/

open scoped NNReal

namespace WantedExt.Chemistry.SurfaceExcessAmountAdsorbedWanted

/-- Surface excess and the aligned-surface conversion to amount adsorbed.

In a closed adsorption system, `n` is the total amount introduced, `cGas` is the
homogeneous gas concentration, and `vGas` is the volume bounded by the Gibbs dividing
surface. The inputs are finite nonnegative quantities in compatible fixed units.
This statement assumes the aligned-surface convention: the Gibbs dividing surface
coincides with the adsorbing surface, and `vAdsorption` is the adsorption-space volume.

The returned triple is `(nGas, nExcess, nAdsorbed)`, with `nGas = cGas * vGas`,
`nExcess = n - nGas`, and `nAdsorbed = nExcess + cGas * vAdsorption` directly in this
aligned case. The gas amount is nonnegative; surface excess and amount adsorbed are
real-valued, allowing negative values without an additional inventory restriction.

Manometry and gravimetry measure surface excess. The approximate equality of the
amounts for vapours below 0.1 MPa, with accurate void-volume or buoyancy corrections
and a dividing surface very close to the adsorbent surface, has no specified error
bound. High-pressure conversion and hydrogen uptake maxima are experimental context.

Sources: Thommes et al., "Physisorption of gases, with special reference to the
evaluation of surface area and pore size distribution", Pure and Applied Chemistry
87 (2015), 1051–1069, Section 2, Eq. (1), https://doi.org/10.1515/pac-2014-1117;
Murray, Dincă and Long, "Hydrogen storage in metal-organic frameworks", Chemical
Society Reviews 38 (2009), 1294–1314, "Excess versus total uptake",
https://doi.org/10.1039/b802256a. -/
def_wanted surface_excess_amount_adsorbed (n cGas vGas vAdsorption : ℝ≥0) :
    { amounts : ℝ≥0 × ℝ × ℝ //
      amounts.1 = cGas * vGas ∧
      amounts.2.1 = (n : ℝ) - (amounts.1 : ℝ) ∧
      amounts.2.2 = amounts.2.1 + (cGas : ℝ) * (vAdsorption : ℝ) }

end WantedExt.Chemistry.SurfaceExcessAmountAdsorbedWanted
