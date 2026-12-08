/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHStarFactorization

/-!
# Tests for the almost-IDP simplex h-star factorization

The smallest allowed parameter gives an h-star polynomial. At parameter three, the coefficients
of the Ehrhart numerator include the first interior pair `(16, 14)`.

## References

* Benjamin Braun, Robert Davis, Derek Hanely, Morgan Lane, and Liam Solus, *The Integer
  Decomposition Property and Weighted Projective Space Simplices*, INTEGERS 24 (2024), Article
  A60, Theorem 13.
-/

namespace MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHStarFactorization

open MetaMathlibExt

example : IsHStarPolynomial (weightedSimplex (almostIDPWeights 2))
    (evenGeometricFactor 2 * almostIDPQuartic) := by
  exact almostIDP_hStar_factorization 2 (by decide)

example : List.ofFn (fun k : Fin 9 => PowerSeries.coeff k.val
    (PowerSeries.mk (fun t => (ehrhart (weightedSimplex (almostIDPWeights 3)) t : ℤ)) *
      (1 - PowerSeries.X) ^ 9)) = [1, 7, 15, 14, 16, 14, 15, 7, 1] := by
  have h := almostIDP_hStar_factorization 3 (by decide)
  unfold IsHStarPolynomial at h
  norm_num only [Fintype.card_fin] at h
  simp only [h, Polynomial.coeff_coe]
  exact almostIDP_hStar_coefficients 3 (by decide)

end MathlibExtTest.Combinatorics.WeightedProjectiveSimplexIDPAlmostIDPHStarFactorization
