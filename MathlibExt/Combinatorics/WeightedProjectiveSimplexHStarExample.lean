/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.WeightedProjectiveSimplexGeometricFactorization
import Mathlib.Tactic.Ring

/-! # A worked example of weighted simplex h-star factors

For the support weights `1` and `2`, taken once and twice respectively, we compute the h-star
formula and its factor data directly from the exponents. No general factorization result is used.
-/

namespace MetaMathlibExt

/-- **Factor data for the weights $(1,2,2)$.** With support $(1,2)$ and multiplicities $(1,2)$,
the expanded weights are $(1,2,2)$, the geometric factor has length $3$, and the second factor
is $1+z$. The explicit h-star formula is $1+2z+2z^2+z^3$. -/
public theorem hStar_factor_data_one_two_two :
    expandSupport ![1, 2] ![1, 2] = [1, 2, 2] ∧
      setupEll ![1, 2] ![1, 2] = 3 ∧
      setupG ![1, 2] ![1, 2] = 1 + Polynomial.X ∧
      hStarFormula [1, 2, 2] = 1 + 2 * Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [setupG, show weightLcm (List.ofFn ![1, 2]) = 2 by decide]
    -- The complementary factors are `2` and `1`, so the two exponents are `0` and `1`.
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      show setupU ![1, 2] ![1, 2] 0 = 0 by decide,
      show setupU ![1, 2] ![1, 2] 1 = 1 by decide, zero_add, pow_zero, pow_one]
  · rw [hStarFormula, show ([1, 2, 2] : List ℕ).sum + 1 = 6 from rfl]
    -- At `b = 0, 1, 2, 3, 4, 5` the exponents are `0, 1, 2, 1, 2, 3`, respectively.
    simp only [Finset.sum_range_succ, Finset.sum_range_zero,
      show weightStatistic [1, 2, 2] 0 = 0 by decide,
      show weightStatistic [1, 2, 2] 1 = 1 by decide,
      show weightStatistic [1, 2, 2] 2 = 2 by decide,
      show weightStatistic [1, 2, 2] 3 = 1 by decide,
      show weightStatistic [1, 2, 2] 4 = 2 by decide,
      show weightStatistic [1, 2, 2] 5 = 3 by decide,
      zero_add, pow_zero, pow_one]
    ring

end MetaMathlibExt
