/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.ConvexSubGaussianComparison
public import MathlibExt.Probability.ConvexSubGaussianComparisonFiniteness
public import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSystemExistsUnique
public import MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower

/-!
# Sharp one-dimensional convex sub-Gaussian comparison: literature requests

The two results below are unproved data, not proofs. The implemented probability
model and characteristic APIs are upstream. The numerical approximations in Davis–Power
Remark 2 are not asserted here, and the solved one-dimensional problem is not an open target.
The finiteness of the comparison constant is proved in
`MathlibExt.Probability.ConvexSubGaussianComparisonFiniteness`, the Davis–Power lower bound
(`davisPowerSharpLower`) is proved in
`MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower`, and the existence and
uniqueness of the Davis–Power system solution (`davisPowerSystem_existsUnique`) is proved in
`MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSystemExistsUnique`, where the
Davis–Power equation data it uses is defined.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open MathlibExt.Probability.ConvexSubGaussianComparison

-- The Davis–Power constant `c_0` (Davis–Power 2026, equation (6)) is defined, as
-- `davisPowerC0Values` and `davisPowerC0`, in
-- `MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSharpLower`; the equation data it
-- is defined from is in
-- `MathlibExt.Probability.ConvexSubGaussianComparisonDavisPowerSystemExistsUnique`. This block
-- holds two lemmas about it.
namespace MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

open Set

theorem davisPowerC0Values_eq_singleton {q : DavisPowerSolution}
    (hq : q.IsValid) (hunique : ∀ r : DavisPowerSolution, r.IsValid → r = q) :
    davisPowerC0Values = {q.c0} := by
  ext c
  constructor
  · rintro ⟨r, hr, hrc⟩
    simpa [hunique r hr] using hrc.symm
  · intro hc
    exact ⟨q, hq, (mem_singleton_iff.mp hc).symm⟩

theorem davisPowerC0_eq_of_unique_solution {q : DavisPowerSolution}
    (hq : q.IsValid) (hunique : ∀ r : DavisPowerSolution, r.IsValid → r = q) :
    davisPowerC0 = q.c0 := by
  rw [davisPowerC0, davisPowerC0Values_eq_singleton hq hunique, csInf_singleton]

end MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

open MathlibExt.Probability.ConvexSubGaussianComparisonWantedDavis

namespace MathlibExt.Probability.ConvexSubGaussianComparisonWanted

/-- **Davis–Power upper bound: $c_0^2$ is an admissible variance factor.** Let $c_0$ be the
Davis–Power constant and $G$ a standard Gaussian. Then $c_0^2 > 0$, and every real random
variable $X$ on a probability space that is measurable and integrable, has mean $0$ and satisfies
$\mathbb{P}(|X| > t) \le 2e^{-t^2/2}$ for all $t \ge 0$ is dominated by $|c_0|\,G$ in the convex
order. Here a real random variable $X$ is dominated by $Y$ in the convex order when
$\mathbb{E} f(X) \le \mathbb{E} f(Y)$ for every convex $f : \mathbb{R} \to \mathbb{R}$ such that
$f(X)$ and $f(Y)$ are integrable.

Source: Davis–Power (2026), Theorem 1, the exact `c0^2` comparator upper bound. -/
public theorem_wanted davisPowerSharpUpper :
    IsAdmissibleConstant (ENNReal.ofReal (davisPowerC0 ^ 2))

/-- **Davis–Power value of the convex sub-Gaussian comparison constant.** The convex
sub-Gaussian comparison constant, the infimum in $[0, \infty]$ of all admissible variance factors,
equals $c_0^2$, where $c_0$ is the Davis–Power constant.

Source: Davis–Power (2026), the exact solved one-dimensional catalogue constant. -/
public theorem_wanted comparisonConstant_eq_davisPowerC0_sq :
    comparisonConstant = ENNReal.ofReal (davisPowerC0 ^ 2)

end MathlibExt.Probability.ConvexSubGaussianComparisonWanted
