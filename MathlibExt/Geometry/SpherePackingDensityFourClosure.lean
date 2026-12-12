/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.SpherePackingDensityFourCert
public import MathlibExt.Geometry.PeriodicApproximation

/-!
# The Cohn–Elkies and Rogers upper bounds in dimension four

Source: H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Annals of
Mathematics 157 (2003), 689--714, arXiv:math/0110009, Theorem 3.1, Appendix A and Table 3.

The two CE2003 Table 3 entries of `SpherePackingDensityFourWanted`, proved with no hypotheses
and under their original names: the exact certificate `cohnElkiesCert4`
(`SpherePackingDensityFourCert`), the bridge from periodic packings to `Δ₄`
(`SpherePackingDensityFourBridge`) and periodic approximation (`periodicApproximation_wanted`,
`MathlibExt.Geometry.PeriodicApproximation`). They live in `MathlibExt.Geometry`
under their exact original names and namespace.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpherePackingDensityFourWanted

/-- **Cohn–Elkies upper bound for sphere packing in dimension four.** The sphere packing density
$\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of all packings of congruent
balls in $\mathbb{R}^4$, satisfies $\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{13126}{100000}$.

Source: CE2003 Table 3. Proved from the exact certificate
`MathlibExt.Geometry.SpherePackingDensityFourCert.cohnElkiesCert4` and periodic approximation. -/
theorem upperBound_CE2003_new_wanted : upperBound_CE2003_new :=
  MathlibExt.Geometry.SpherePackingDensityFourCert.upperBound_CE2003_new_of_approx
    periodicApproximation_wanted

/-- **Rogers upper bound for sphere packing in dimension four.** The sphere packing density
$\Delta_4$ of $\mathbb{R}^4$, the supremum of the upper densities of all packings of congruent
balls in $\mathbb{R}^4$, satisfies $\Delta_4 \le \frac{\pi^2}{2} \cdot \frac{13127}{100000}$.

Source: CE2003 Table 3. Follows from the Cohn–Elkies bound `0.13126`. -/
theorem upperBound_CE2003_Rogers_wanted : upperBound_CE2003_Rogers :=
  MathlibExt.Geometry.SpherePackingDensityFourBridge.upperBound_CE2003_Rogers_of_new
    upperBound_CE2003_new_wanted

end MathlibExt.Geometry.SpherePackingDensityFourWanted
