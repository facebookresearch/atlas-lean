/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower
import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpUpper

/-!
# Davis–Power value of the convex sub-Gaussian comparison constant

This file proves `comparisonConstant_eq_davisPowerC0_sq`: the convex sub-Gaussian comparison
constant `comparisonConstant`, the infimum of the admissible variance factors, equals `c0 ^ 2`,
where `c0` is the Davis–Power constant `davisPowerC0`.

By the upper bound `davisPowerSharpUpper`, `c0 ^ 2` is itself an admissible variance factor, so
the set of admissible variance factors is nonempty and its infimum is at most `c0 ^ 2`. By the
lower bound `davisPowerSharpLower`, every admissible variance factor is at least `c0 ^ 2`. So the
infimum is attained, at `c0 ^ 2`.

## Implementation notes

The theorem keeps the full name it had in the `WantedExt` module
`ConvexSubGaussianComparisonWanted`, so its namespace is
`MathlibExt.Probability.ConvexSubGaussianComparisonWanted`.

## References

* [D. Davis and S. Power, *The sharp one-dimensional convex sub-Gaussian comparison constant*
  (Theorem 1)][davis2026sharp]
-/

public section

open MathlibExt.Probability.ConvexSubGaussianComparison
open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExt.Probability.ConvexSubGaussianComparisonWanted

/-- **Davis–Power value of the convex sub-Gaussian comparison constant.** The convex
sub-Gaussian comparison constant, the infimum in $[0, \infty]$ of all admissible variance factors,
equals $c_0^2$, where $c_0$ is the Davis–Power constant.

Source: Davis–Power (2026), the exact solved one-dimensional catalogue constant. -/
theorem comparisonConstant_eq_davisPowerC0_sq :
    comparisonConstant = ENNReal.ofReal (davisPowerC0 ^ 2) :=
  le_antisymm (comparisonConstant_le_of_isAdmissibleConstant davisPowerSharpUpper)
    ((le_comparisonConstant_iff _).2 davisPowerSharpLower)

end MathlibExt.Probability.ConvexSubGaussianComparisonWanted
