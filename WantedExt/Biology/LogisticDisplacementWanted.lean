/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.Logistic

/-!
# Logistic displacement and constant differential reporting

Two exponentially growing variant incidences give a logistic frequency whose log-odds slope
is the difference of their growth rates. Constant reporting probabilities shift the intercept.
-/

@[expose] public section

namespace WantedExt.Biology.LogisticDisplacementWanted

open Real Filter
open scoped Topology
open MathlibExt.Biology.Dynamics.Logistic (logistic)

/-- **Logistic displacement and invariance under differential reporting.** For positive initial
incidences `a₁`, `a₂` and arbitrary real growth rates `r₁`, `r₂`, the true frequency `p` is the
existing logistic solution with rate `r₂ - r₁`, carrying capacity `1` and initial frequency
`a₂ / (a₁ + a₂)`. Its log-odds have slope `r₂ - r₁`, and it tends to `1` at positive infinity
when that rate is positive.

For constant reporting probabilities `x₁`, `x₂` in `(0, 1]`, the share `q` of expected reported
incidence is the same logistic solution with initial amplitudes `a₁ * x₁`, `a₂ * x₂`.
Reporting shifts the log-odds intercept by `log (x₂ / x₁)` and preserves the slope. If the growth
rates are equal, `q` is constant. This `q` is a ratio of expected incidences, rather than the
expectation of the random observed fraction. Random observed fractions may fluctuate even under
equal growth.

Source: N. G. Davies, S. Abbott, R. C. Barnard et al., "Estimated transmissibility and impact of
SARS-CoV-2 lineage B.1.1.7 in England", Science 372 (2021), eabg3055, Materials and methods,
"Competitive advantage and increased growth rate" and "Apparent growth of VOC 202012/01 not a
result of testing artifacts", https://doi.org/10.1126/science.abg3055. -/
public theorem_wanted logisticDisplacement_differentialReporting {a₁ a₂ : ℝ} (r₁ r₂ : ℝ)
    (ha₁ : 0 < a₁) (ha₂ : 0 < a₂) :
    let p : ℝ → ℝ := fun t =>
      a₂ * exp (r₂ * t) / (a₁ * exp (r₁ * t) + a₂ * exp (r₂ * t))
    (∀ t : ℝ, p t = logistic (r₂ - r₁) 1 (a₂ / (a₁ + a₂)) t) ∧
    (∀ t : ℝ, log (p t / (1 - p t)) = log (a₂ / a₁) + (r₂ - r₁) * t) ∧
    (0 < r₂ - r₁ → Tendsto p atTop (𝓝 1)) ∧
    (∀ (x₁ x₂ : ℝ) (hx₁ : 0 < x₁) (hx₁_le : x₁ ≤ 1) (hx₂ : 0 < x₂) (hx₂_le : x₂ ≤ 1),
      let q : ℝ → ℝ := fun t =>
        a₂ * x₂ * exp (r₂ * t) /
          (a₁ * x₁ * exp (r₁ * t) + a₂ * x₂ * exp (r₂ * t))
      (∀ t : ℝ, q t = logistic (r₂ - r₁) 1
        (a₂ * x₂ / (a₁ * x₁ + a₂ * x₂)) t) ∧
      (∀ t : ℝ, log (q t / (1 - q t)) =
        log (a₂ * x₂ / (a₁ * x₁)) + (r₂ - r₁) * t) ∧
      (∀ t : ℝ, log (q t / (1 - q t)) = log (p t / (1 - p t)) + log (x₂ / x₁)) ∧
      (r₁ = r₂ → ∀ t : ℝ, q t = a₂ * x₂ / (a₁ * x₁ + a₂ * x₂)))

end WantedExt.Biology.LogisticDisplacementWanted
