/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate
public import MathlibExt.Geometry.KissingNumberFiveFortyLeSphericalCodeMaximumFiveHalf

/-!
# Bounds and conjecture for the five-dimensional kissing number

The kissing number in dimension five is the supremum of the cardinalities of finite sets of
unit vectors in `ℝ⁵` with pairwise inner products at most `1/2` for distinct vectors. The proved
lower bound `forty_le_sphericalCodeMaximum_five_half` and the wanted upper bound below give the
published interval from forty to forty-four. The second wanted statement records the open
conjecture that the lower endpoint is exact; it is not a proof of that conjecture.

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

/-- **Upper bound for the five-dimensional kissing number, as a statement.** This is the statement
that $A(5, 1/2) \le 44$, where $A(5, 1/2)$ is the supremum, in the extended natural numbers, of the
sizes $|C|$ of finite sets $C$ of unit vectors of $\mathbb{R}^5$ (standard inner product) with
$\langle x, y \rangle \le 1/2$ for all distinct $x, y \in C$.

Source: Mittelmann and Vallentin, *High-accuracy semidefinite programming bounds for kissing
numbers*, Table 1. -/
public theorem_wanted sphericalCodeMaximum_five_half_le_fortyFour :
    sphericalCodeMaximum 5 (1 / 2) ≤ 44

/-- **Conjectural five-dimensional kissing number.** Let $A(5, 1/2)$ be the supremum, in the
extended natural numbers, of the sizes of finite sets of unit vectors in `ℝ⁵` whose distinct
vectors have inner product at most `1/2`. The conjecture is that $A(5, 1/2) = 40$.

This remains open: `forty_le_sphericalCodeMaximum_five_half` proves only the lower bound, while
`sphericalCodeMaximum_five_half_le_fortyFour` records the published upper bound of forty-four.

Source: H. Cohn and I. Rajagopal, *Variations on Five-Dimensional Sphere Packings*, Discrete &
Computational Geometry 76 (2026), Section 2 ("The kissing number in five dimensions appears to
be 40, although the best upper bound that has been proved is 44"). See also D. Davis,
P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics*, constant 29,
revision `2d4c0317dcb1170f17f5eb1577bf8dbefbeccf50`. -/
public theorem_wanted sphericalCodeMaximum_five_half_eq_forty :
    sphericalCodeMaximum 5 (1 / 2) = 40

end MathlibExt.Geometry.SphericalCode
