/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

/-! # Geometric and intrinsic stopping fractions for photons -/

namespace WantedExt.Physics

/-- For a fixed photon energy and measurement arrangement, assume photons travel straight to the
detector without intervening absorption or scattering. Of `M > 0` emitted photons, `I > 0` reach
the detector and `K` of these are stopped in it, with `0 ≤ K ≤ I ≤ M`. The geometric fraction is
`g = I / M` and the intrinsic stopping fraction is `s = K / I`, so the fraction of all emitted
photons stopped in the detector is `K / M = g * s`.

Counts are natural numbers coerced to real numbers before division. This identity follows by
cancellation and assumes no independence. The hypothesis `I > 0` excludes the physically undefined
observed intrinsic ratio when `I = 0`. Stopped photons need not give accepted electronic pulses;
these dimensionless fractions are not count rates per becquerel.

Source: D. L. Bailey, J. L. Humm, A. Todd-Pokropek and A. van Aswegen (eds.),
*Nuclear Medicine Physics: A Handbook for Teachers and Students*, IAEA (2014), §10.3.1,
“Sensitivity”, [handbook](https://www-pub.iaea.org/MTCD/Publications/PDF/Pub1617web-1294055.pdf). -/
public theorem_wanted geometric_intrinsic_stopping_fractions {M I K : ℕ}
    (hM : 0 < M) (hI : 0 < I) (hKI : K ≤ I) (hIM : I ≤ M) :
    let g : ℝ := (I : ℝ) / (M : ℝ)
    let s : ℝ := (K : ℝ) / (I : ℝ)
    (K : ℝ) / (M : ℝ) = g * s

end WantedExt.Physics
