/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import MathlibExt.Probability.Statistics.UStatistic

/-!
# The logistic pairwise-difference limit

We state the limit in the independent logistic model of Heinzel and Schweinsberg. The sample
size here counts the logistic observations, not the size of the original genealogical sample.
We do not state the separate convergence theorem at finite sampling times.
-/

@[expose] public section

open MeasureTheory

namespace ProbabilityTheory.LogisticPairwise

set_option autoImplicit false

/-- The standard logistic measure, with density `exp(x) / (1 + exp(x))²` on `ℝ`.

Source: Heinzel and Schweinsberg, *Estimating the growth rate of a birth and death process using
data from a small sample*, arXiv:2508.16110v3, Section 2.2, the logistic density (2.4) of the
limiting model (2.5). -/
noncomputable def standardMeasure : Measure ℝ :=
  volume.withDensity fun x => ENNReal.ofReal (Real.exp x / (1 + Real.exp x) ^ 2)

/-- The limiting-model estimator at rate `r` is `r` divided by the average of
`max (x i - x j) 0` over ordered pairs of distinct observations. If there are fewer than two
observations or that average is zero, the estimator is zero by Lean's division convention.

Source: Heinzel and Schweinsberg, arXiv:2508.16110v3, Section 3.2, the estimator in Lemma 3.1
written in terms of the independent logistic observations. -/
noncomputable def rateEstimate (r : ℝ) {n : ℕ} (x : Fin n → ℝ) : ℝ :=
  r / uStatistic (m := 2) (fun y : Fin 2 → ℝ => max (y 0 - y 1) 0) x

/-- Let the sample of size `n` have the product law of `n` independent standard logistic
observations. The centered estimator `√(n + 1) * (rateEstimate r x - r)` converges in law
to a mean-zero normal with variance `r² * (4 - π² / 3)`. Here `n` counts the logistic
observations, one fewer than the original genealogical sample size. Positivity of `r` is the
source's standing assumption. The statement uses `μ = standardMeasure` with its
probability-measure instance supplied explicitly.

Source: Heinzel and Schweinsberg, arXiv:2508.16110v3, Section 3.2, Lemma 3.1. -/
public theorem_wanted tendstoInDistribution_rateEstimate (r : ℝ) (_hr : 0 < r)
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ = standardMeasure) :
    TendstoInDistribution
      (fun (n : ℕ) (x : Fin n → ℝ) => Real.sqrt ((n : ℝ) + 1) * (rateEstimate r x - r))
      Filter.atTop id (fun n => Measure.pi fun _ : Fin n => μ)
      (gaussianReal 0 (r ^ 2 * (4 - Real.pi ^ 2 / 3)).toNNReal)

end ProbabilityTheory.LogisticPairwise
