/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate

/-!
# Bounds for the five-dimensional kissing number

The kissing number in dimension five is the supremum of the cardinalities of finite sets of
unit vectors in `ℝ⁵` with pairwise inner products at most `1/2` for distinct vectors. The two
bounds below do not assert that either endpoint is optimal.

## References

* P. Boyvalenkov, S. Dodunekov and O. Musin, *A survey on the kissing numbers*, Serdica Math. J.
  **38** (2012), 507–522. <https://arxiv.org/abs/1507.03631>
* H. D. Mittelmann and F. Vallentin, *High-accuracy semidefinite programming bounds for kissing
  numbers*, Experimental Mathematics **19** (2010), 175–179. <https://arxiv.org/abs/0902.1105>
* D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics*,
  [constant 29](https://github.com/teorth/optimizationproblems/blob/2d4c0317dcb1170f17f5eb1577bf8dbefbeccf50/constants/29a.md).
-/

@[expose] public section

namespace MathlibExt.Geometry.SphericalCode

/-- **Forty points in a five-dimensional kissing configuration.** The maximum size of a
spherical code in dimension five at inner-product cutoff `1/2` is at least `40`.

Source: Boyvalenkov, Dodunekov and Musin, *A survey on the kissing numbers*, dimension five. -/
public theorem_wanted forty_le_sphericalCodeMaximum_five_half :
    40 ≤ sphericalCodeMaximum 5 (1 / 2)

/-- **Upper bound for the five-dimensional kissing number.** The maximum size of a spherical
code in dimension five at inner-product cutoff `1/2` is at most `44`.

Source: Mittelmann and Vallentin, *High-accuracy semidefinite programming bounds for kissing
numbers*, Table 1. -/
public theorem_wanted sphericalCodeMaximum_five_half_le_fortyFour :
    sphericalCodeMaximum 5 (1 / 2) ≤ 44

end MathlibExt.Geometry.SphericalCode
