/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.ComputerScience.DiscreteGaussianWanted

@[expose] public section

namespace Cslib.Crypto.DiscreteGaussian

set_option autoImplicit false

/-- **Shifted lattice Gaussian mass is maximized at the origin.** For every discrete subgroup
`L` of a finite-dimensional real inner-product space, every width `s > 0` and every center `c`,
the Gaussian mass of `L` centered at `c` is at most the zero-centered mass:
`ρ_{s,c}(L) ≤ ρ_{s,0}(L)`. No full-rank hypothesis is needed. Micciancio and Regev, Lemma 2.9,
prove the full-rank case. The source does not prove the version stated here for a proper lattice
span and a centre outside that span.

Sources: D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian
Measures", SIAM Journal on Computing 37(1), 2007. -/
public theorem_wanted shiftedGaussianMass_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (L : Submodule ℤ E)
    [DiscreteTopology L] (s : ℝ) (hs : 0 < s) (c : E) :
    gaussianMass s c (L : Set E) ≤ gaussianMass s 0 (L : Set E)

end Cslib.Crypto.DiscreteGaussian
