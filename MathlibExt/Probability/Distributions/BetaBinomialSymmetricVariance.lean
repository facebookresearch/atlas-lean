/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.BetaBinomial

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The symmetric beta-binomial variance and its moment matching

For equal shape parameters the beta-binomial variance collapses to a one-parameter formula, and
that formula inverts in closed form. The inversion is the moment-matching step that fits the
shape parameter of a symmetric beta-binomial to an observed variance, as in the mixture model
for allelic imbalance across coverage bins.

## Main results

* `variance_betaBinomial_self`: `Var M = n (2a + n) / (4 (2a + 1))` when both shapes equal `a`.
* `shape_eq_of_variance_betaBinomial_self`: that identity, read with `n = 2C` as an equation for
  `a`, gives `a = ((2C)² - 4Σ) / (8Σ - 4C)`.

## References

* A. Mendelevich, S. Vinogradova, S. Gupta, A. A. Mironov, S. R. Sunyaev and A. A. Gimelbrant,
  *Replicate sequencing libraries are important for quantification of allelic imbalance*,
  Nature Communications 12 (2021), 3370, Methods, Eqs. (3)–(11).
-/

@[expose] public section

open Finset

namespace ProbabilityTheory

/-- **Variance of a symmetric beta-binomial law.** For a shape parameter `a > 0` and `n` trials,
the beta-binomial law with both shapes equal to `a` has

`Var M = n (2a + n) / (4 (2a + 1))`.

This is `variance_betaBinomial` at `α = β = a`, where the success probability
`π = a / (a + a)` is `1 / 2`.

Source: A. Mendelevich et al., *Replicate sequencing libraries are important for quantification
of allelic imbalance*, Nature Communications 12 (2021), 3370, Methods, Eq. (7). -/
public theorem variance_betaBinomial_self {n : ℕ} {a : ℝ} (ha : 0 < a) :
    ∑ k ∈ range (n + 1), (k : ℝ) ^ 2 * betaBinomialPMF n a a k -
        (∑ k ∈ range (n + 1), (k : ℝ) * betaBinomialPMF n a a k) ^ 2 =
      n * (2 * a + n) / (4 * (2 * a + 1)) := by
  rw [variance_betaBinomial ha ha]
  have h2 : a + a ≠ 0 := by linarith
  have h3 : a + a + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- **Moment matching for a symmetric beta-binomial.** Writing the number of trials as `n = 2C`
and the variance as `Σ`, the identity `Σ = 2C (2a + 2C) / (4 (2a + 1))` of
`variance_betaBinomial_self` determines the shape parameter:

`a = ((2C)² - 4Σ) / (8Σ - 4C)`,

provided `8Σ ≠ 4C`. The hypothesis is the identity cleared of its denominator, so no positivity
of `a` is needed; the excluded case `8Σ = 4C` is where the identity no longer depends on `a`.

Source: A. Mendelevich et al., *Replicate sequencing libraries are important for quantification
of allelic imbalance*, Nature Communications 12 (2021), 3370, Methods, Eqs. (7)–(8), the
moment-matching M-step of the EM algorithm. -/
public theorem shape_eq_of_variance_betaBinomial_self {a C S : ℝ}
    (hvar : S * (4 * (2 * a + 1)) = 2 * C * (2 * a + 2 * C)) (hne : 8 * S - 4 * C ≠ 0) :
    a = ((2 * C) ^ 2 - 4 * S) / (8 * S - 4 * C) := by
  rw [eq_div_iff hne]
  linarith [hvar]

end ProbabilityTheory
