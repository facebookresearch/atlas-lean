/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Distributions.PoissonGamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

namespace WantedExt.Biology.CompositeMotifSigWanted

open MeasureTheory ProbabilityTheory
open scoped NNReal BigOperators

/-- The inclusive Poisson upper tail `P(X ≥ k)` for mean `r`.
At `k = 0` it is one; at `k + 1` it is `1 - poissonCDF r k`. -/
noncomputable def poissonTailProbability (r : ℝ≥0) : ℕ → ℝ
  | 0 => 1
  | k + 1 => 1 - poissonCDF r k

/-- The raw Sig score `-log p`, with its probability interpretation restricted to `0 < p`.
This uses the natural logarithm and does not apply a multiple-testing correction. -/
noncomputable def sigScore (p : ℝ) : ℝ := -Real.log p

/-- For finitely many jointly independent, almost-everywhere measurable real random variables
`X i` and arbitrary real thresholds `k i`, the probability that their sum reaches the sum of
thresholds is at least the product of their individual inclusive upper-tail probabilities.
The two-variable lemma is the instance `n = 2`.

If the individual tail probabilities are positive, the composite raw Sig score is at most
the sum of the individual scores. If also `n > 0` and the composite score is `σ`, some
instantiation has score at least `σ / n`. Positivity is required only for the logarithmic
conclusions, and nonemptiness only for the existential conclusion. These are raw scores,
before the practical Bonferroni correction.

For Poisson motif occurrence counts `C i : Ω → ℕ` with laws `poissonMeasure (r i)` and
observed counts `c i`, take `X i ω = (C i ω : ℝ)` and `k i = (c i : ℝ)`. The laws supply
almost-everywhere measurability and identify the individual probabilities with
`poissonTailProbability (r i) (c i)`. No Poisson assumption restricts the general bound.

Source: J. M. Carlson, A. Chakravarty, R. S. Khetani and R. H. Gross,
"Bounded search for de novo identification of degenerate cis-regulatory elements",
BMC Bioinformatics 7:254 (2006), Lemmas 1–2, Corollary 1, Equations 4–5 and Theorem 1,
https://doi.org/10.1186/1471-2105-7-254. -/
public theorem_wanted compositeMotif_sig_le_sum {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ) (X : Fin n → Ω → ℝ)
    (k : Fin n → ℝ) (hMeas : ∀ i, AEMeasurable (X i) P)
    (hIndep : iIndepFun X P) :
    let pM := P.real {ω | (∑ i, k i) ≤ ∑ i, X i ω}
    let p := fun i => P.real {ω | k i ≤ X i ω}
    (∏ i, p i) ≤ pM ∧
      ((∀ i, 0 < p i) →
        sigScore pM ≤ (∑ i, sigScore (p i)) ∧
          (∀ σ : ℝ, 0 < n → sigScore pM = σ →
            ∃ i : Fin n, σ / (n : ℝ) ≤ sigScore (p i)))

end WantedExt.Biology.CompositeMotifSigWanted
