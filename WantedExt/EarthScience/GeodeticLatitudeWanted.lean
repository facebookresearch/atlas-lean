/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

@[expose] public noncomputable section

namespace EarthScience

/-- Geodetic latitude in radians, computed from the outward ellipsoid normal. -/
def geodetic_latitude (a b x y z : ℝ) : ℝ :=
  Real.arcsin ((z / b ^ 2) /
    Real.sqrt (x ^ 2 / a ^ 4 + y ^ 2 / a ^ 4 + z ^ 2 / b ^ 4))

/-- On the reference ellipsoid with semiaxes `a ≥ b > 0`, geodetic latitude is the
principal inverse-sine angle of the outward normal above the equatorial plane, in radians.
The normal `(x / a², y / a², z / b²)` is nonzero, its Euclidean length is positive,
and its normalized vertical component belongs to `[-1, 1]`. Latitude belongs to
`[-π / 2, π / 2]`, has the sign of `z` (positive northward), and is `π / 2` and
`-π / 2` at the north and south poles. The case `a = b` and both poles are included.

Sources: J. P. Snyder, *Map Projections: A Working Manual*, USGS Professional Paper 1395
(1987), §2, pp. 8–10, and §3, pp. 11–19, especially “Auxiliary latitudes,” p. 13,
https://pubs.usgs.gov/pp/1395/report.pdf; Penn State GEOG 160, §2.4 “The Nearly Spherical
Earth,” especially §2.4.1, https://courses.ems.psu.edu/geog160/node/1915. -/
theorem_wanted geodetic_latitude_spec (a b x y z : ℝ)
    (hba : b ≤ a) (hb : 0 < b)
    (hp : (x ^ 2 + y ^ 2) / a ^ 2 + z ^ 2 / b ^ 2 = 1) :
    let nx := x / a ^ 2
    let ny := y / a ^ 2
    let nz := z / b ^ 2
    let ρ := Real.sqrt (nx ^ 2 + ny ^ 2 + nz ^ 2)
    (nx, ny, nz) ≠ (0, 0, 0) ∧
    0 < ρ ∧
    |nz| ≤ ρ ∧
    nz / ρ ∈ Set.Icc (-1) 1 ∧
    geodetic_latitude a b x y z = Real.arcsin (nz / ρ) ∧
    geodetic_latitude a b x y z ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) ∧
    (0 < z → 0 < geodetic_latitude a b x y z) ∧
    (z < 0 → geodetic_latitude a b x y z < 0) ∧
    (z = 0 → geodetic_latitude a b x y z = 0) ∧
    geodetic_latitude a b 0 0 b = Real.pi / 2 ∧
    geodetic_latitude a b 0 0 (-b) = -(Real.pi / 2)

end EarthScience
