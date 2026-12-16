/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianCdf

/-!
# The O'Brien–Fleming alpha-spending function

The Lan–DeMets alpha-spending function of O'Brien–Fleming type gives, at each information time
$t \in (0, 1]$, the share of the significance level $\alpha$ that a group sequential test may
have spent by then: $2 - 2\,\Phi(z_{\alpha/2}/\sqrt{t})$ for a two-sided test and
$1 - \Phi(z_\alpha/\sqrt{t})$ for a one-sided one, where $\Phi$ is the standard normal
distribution function and $z_p = \Phi^{-1}(1 - p)$. It spends nothing at $t = 0$.

## Main definitions

* `obrienFlemingSpending oneSided α hα`: the spending function, with its values on $[0, 1]$.

## Implementation notes

The function is $0$ at every $t \le 0$ and follows the formula at every $t > 0$, beyond $1$
included; the statement fixes only its values on $[0, 1]$. The hypothesis on $\alpha$ is part
of the statement and is not needed to define the function. The quantile is the generalized
inverse `cdfQuantile` of `MathlibExt.Probability.Quantile`.
-/

public section

open ProbabilityTheory

namespace MathlibExt.Probability.Statistics.MultipleTesting

set_option linter.unusedVariables false in
/-- **Lan–DeMets O'Brien–Fleming-type alpha-spending function.** Let `Φ` be the standard
normal cdf. For `oneSided = false` and `0 < α < 1`, set `z = Φ⁻¹(1 - α / 2)` and define
`f(0) = 0` and `f(t) = 2 - 2 * Φ(z / √t)` for `0 < t ≤ 1`. For `oneSided = true` and
`0 < α < 1 / 2`, set `z = Φ⁻¹(1 - α)` and instead define `f(t) = 1 - Φ(z / √t)` at
positive information times, again with `f(0) = 0`.

Only the values on `[0, 1]` are fixed; values outside `[0, 1]` are unconstrained. The quantile
is the generalized inverse `cdfQuantile`.

Sources: K. K. G. Lan and D. L. DeMets, "Discrete sequential boundaries for clinical trials",
Biometrika 70(3) (1983), 659–663, Section 3, https://doi.org/10.1093/biomet/70.3.659;
C. Jennison and B. W. Turnbull, *Group Sequential Methods with Applications to Clinical Trials*
(2000), Chapter 7, https://doi.org/10.1201/9780367805326. -/
@[nolint unusedArguments]
noncomputable def obrienFlemingSpending (oneSided : Bool) (α : ℝ)
    (hα : α ∈ Set.Ioo (0 : ℝ) (if oneSided then 1 / 2 else 1)) :
    let Φ := cdf (gaussianReal 0 1)
    let z := cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2)
    {f : ℝ → ℝ // f 0 = 0 ∧
      ∀ t ∈ Set.Ioc (0 : ℝ) 1,
        f t = if oneSided then 1 - Φ (z / Real.sqrt t) else 2 - 2 * Φ (z / Real.sqrt t)} :=
  let Φ := cdf (gaussianReal 0 1)
  let z := cdfQuantile (gaussianReal 0 1) (if oneSided then 1 - α else 1 - α / 2)
  ⟨fun t => if t ≤ 0 then 0 else
      if oneSided then 1 - Φ (z / Real.sqrt t) else 2 - 2 * Φ (z / Real.sqrt t),
    ite_eq_left le_rfl, fun _ ht => ite_eq_right (not_le.mpr ht.1)⟩

end MathlibExt.Probability.Statistics.MultipleTesting
