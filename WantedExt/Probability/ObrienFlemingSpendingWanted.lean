/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.GaussianCdf
public import MathlibExt.Probability.Statistics.MultipleTesting.Adaptive.AlphaSpending

public section

open ProbabilityTheory

namespace MathlibExt.Probability.Statistics.MultipleTesting

/-- **Lan–DeMets O'Brien–Fleming-type alpha-spending function.** Let `Φ` be the standard
normal cdf. For `oneSided = false` and `0 < α < 1`, set `z = Φ⁻¹(1 - α / 2)` and define
`f(0) = 0` and `f(t) = 2 - 2 * Φ(z / √t)` for `0 < t ≤ 1`. For `oneSided = true` and
`0 < α < 1 / 2`, set `z = Φ⁻¹(1 - α)` and instead define `f(t) = 1 - Φ(z / √t)` at
positive information times, again with `f(0) = 0`.

The object is an alpha-spending function at level `α`, using the existing defining conditions:
zero spend at `0`, monotonicity on `[0, 1]`, and spend at `1` at most `α`. Its restriction to
`[0, 1]` therefore takes values in `[0, α]`. The quantile is the generalized inverse `cdfQuantile`.

Sources: K. K. G. Lan and D. L. DeMets, "Discrete sequential boundaries for clinical trials",
Biometrika 70(3) (1983), 659–663, Section 3, https://doi.org/10.1093/biomet/70.3.659;
C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*
(2000), Chapter 7, https://doi.org/10.1201/9780367805326. -/
def_wanted obrienFlemingSpending (oneSided : Bool) (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (if oneSided then 1 / 2 else 1)) :
    let Φ := cdf (gaussianReal 0 1)
    let z := cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2)
    {f : ℝ → ℝ // IsAlphaSpendingFunction α f ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        f t = if oneSided then 1 - Φ (z / Real.sqrt t) else 2 - 2 * Φ (z / Real.sqrt t)}

end MathlibExt.Probability.Statistics.MultipleTesting
