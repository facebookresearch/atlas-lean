/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Variance

@[expose] public section

namespace WantedExt.Biology.ProportionalityWanted

open MeasureTheory ProbabilityTheory

/-- The proportionality coefficient and its identities for two square-integrable real random
variables under a probability law. For gene expression, take `A ω = log (s ω * Xᵢ ω)` and
`B ω = log (s ω * Xⱼ ω)`, the logged absolute amounts. Square-integrability supplies finite
second moments and almost-everywhere measurability.

For a positive variance sum, `ρ` is twice the covariance divided by that sum, lies in `[-1, 1]`,
and equals `1` or `-1` exactly when the difference or sum has zero variance, respectively.
The variance contrast gives Proposition 1(i). When both original variances are positive,
`r` is Pearson correlation, `β` is the ratio of the standard deviation of `B` to that of `A`
(Erb and Notredame note that `β` is the unsigned standardized major axis slope), and `φ` is the
asymmetric statistic: `φ = 1 + β² - 2βr = (1 - ρ)(1 + β²)`. Proposition 1(ii) expresses `ρ`
using `r` and `β`, and Proposition 1(iv) gives the coefficient of the oriented pair `(A+B, A-B)`.
Proposition 1(iii) uses `T = Var(A-B) / Var(A+B)`, the squared transformed slope, when the sum
variance is positive; its reciprocal form additionally requires positive difference variance.

Source: I. Erb and C. Notredame, "How should we measure proportionality on relative gene
expression data?", Theory in Biosciences 135 (2016), 21–36, equations (1)–(2) and
Proposition 1, https://doi.org/10.1007/s12064-015-0220-8. -/
public theorem_wanted proportionality_identities
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Ω → ℝ) (hA : MemLp A 2 μ) (hB : MemLp B 2 μ)
    (hsum : 0 < Var[A; μ] + Var[B; μ]) :
    let ρ : (Ω → ℝ) → (Ω → ℝ) → ℝ := fun U V =>
      2 * cov[U, V; μ] / (Var[U; μ] + Var[V; μ])
    ρ A B ∈ Set.Icc (-1) 1 ∧
    (ρ A B = 1 ↔ Var[A - B; μ] = 0) ∧
    (ρ A B = -1 ↔ Var[A + B; μ] = 0) ∧
    ρ A B = 1 - Var[A - B; μ] / (Var[A; μ] + Var[B; μ]) ∧
    (∀ (hApos : 0 < Var[A; μ]) (hBpos : 0 < Var[B; μ]),
      let r := cov[A, B; μ] / (Real.sqrt Var[A; μ] * Real.sqrt Var[B; μ])
      let β := Real.sqrt (Var[B; μ] / Var[A; μ])
      let φ := Var[A - B; μ] / Var[A; μ]
      φ = 1 + β ^ 2 - 2 * β * r ∧
      φ = (1 - ρ A B) * (1 + β ^ 2) ∧
      ρ A B = 2 * r / (β + 1 / β) ∧
      ρ (A + B) (A - B) = (1 - β ^ 2) / (1 + β ^ 2)) ∧
    (∀ (hplus : 0 < Var[A + B; μ]),
      let T := Var[A - B; μ] / Var[A + B; μ]
      ρ A B = (1 - T) / (1 + T) ∧
      (∀ (hminus : 0 < Var[A - B; μ]),
        ρ A B = 1 - 2 / (1 + 1 / T)))

end WantedExt.Biology.ProportionalityWanted
