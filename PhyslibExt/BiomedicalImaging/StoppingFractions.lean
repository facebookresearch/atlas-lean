/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic

/-!
# Geometric and intrinsic stopping fractions for photons

The fraction of emitted photons stopped in a detector is the geometric fraction times the
intrinsic stopping fraction.

## i. Overview

Of `M > 0` photons emitted at a fixed energy in a fixed measurement arrangement, travelling to the
detector without intervening absorption or scattering, `I > 0` reach the detector and `K` of these
are stopped in it. The geometric fraction `I / M` times the intrinsic stopping fraction `K / I` is
the fraction `K / M` of all emitted photons stopped in the detector.

## ii. Key results

* `geometric_intrinsic_stopping_fractions`: `K / M = (I / M) * (K / I)`.

## iii. Table of contents

* A. The stopped fraction as a product.

## iv. References

* D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.), *Nuclear Medicine
  Physics: A Handbook for Teachers and Students*, IAEA (2014), §10.3.1, “Sensitivity”.
-/

@[expose] public section

namespace PhyslibExt.BiomedicalImaging.StoppingFractions

/-! ## A. The stopped fraction as a product. -/

/-- For a fixed photon energy and measurement arrangement, assume photons travel straight to the
detector without intervening absorption or scattering. Of `M > 0` emitted photons, `I > 0` reach
the detector and `K` of these are stopped in it, with `0 ≤ K ≤ I ≤ M`. The geometric fraction is
`g = I / M` and the intrinsic stopping fraction is `s = K / I`, so the fraction of all emitted
photons stopped in the detector is `K / M = g * s`.

Counts are natural numbers coerced to real numbers before division. This identity follows by
cancellation and assumes no independence. The hypothesis `I > 0` excludes the physically undefined
observed intrinsic ratio when `I = 0`. Stopped photons need not give accepted electronic pulses;
these dimensionless fractions are not count rates per becquerel.

Proved from Mathlib's `div_mul_div_cancel₀'`.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014), §10.3.1,
“Sensitivity”, [handbook](https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf). -/
theorem geometric_intrinsic_stopping_fractions {M I K : ℕ}
    (_hM : 0 < M) (hI : 0 < I) (_hKI : K ≤ I) (_hIM : I ≤ M) :
    let g : ℝ := (I : ℝ) / (M : ℝ)
    let s : ℝ := (K : ℝ) / (I : ℝ)
    (K : ℝ) / (M : ℝ) = g * s :=
  (div_mul_div_cancel₀' (Nat.cast_ne_zero.mpr hI.ne' : (I : ℝ) ≠ 0) (M : ℝ) (K : ℝ)).symm

end PhyslibExt.BiomedicalImaging.StoppingFractions
