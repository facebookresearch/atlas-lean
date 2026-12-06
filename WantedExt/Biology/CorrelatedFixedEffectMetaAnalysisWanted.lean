/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.CorrelatedFixedEffectMetaAnalysis

open Matrix MeasureTheory ProbabilityTheory WithLp
open MathlibExt.Probability.Statistics.MetaAnalysis

namespace WantedExt.Biology.CorrelatedFixedEffectMetaAnalysisWanted

/-- **Fixed-effects meta-analysis of correlated effect estimates.** For a finite, nonempty
collection of estimates with joint Gaussian law, common mean `β`, and known positive definite
covariance `Ω`, the pooled estimate is `1ᵀ Ω⁻¹ y / d`, where `d = 1ᵀ Ω⁻¹ 1 > 0`. Its mean is
`β` and its variance is `d⁻¹`; under `β = 0`, division by its standard error gives a standard
normal law. It minimizes variance among all linear estimators whose weights sum to one and
maximizes the Gaussian likelihood over the common mean. Diagonal covariance gives the existing
inverse-variance-weighted average and reciprocal total inverse variance.

The finite, nonempty index set and measurable probability space make explicit the conditions
needed for these statistical assertions. The covariance may have nonzero off-diagonal entries,
and the competing linear weights are arbitrary real numbers.

Source: J. H. Sul, B. Han, C. Ye, T. Choi and E. Eskin, "Effectively identifying eQTLs from
multiple tissues by combining mixed model and meta-analytic approaches", PLoS Genetics 9 (2013),
e1003491, Materials and Methods, Equations (3), (4), (5), (7), and "Accounting for covariance
of effect size estimates", https://doi.org/10.1371/journal.pgen.1003491. -/
public theorem_wanted correlatedFixedEffectMetaAnalysis {T : ℕ} [NeZero T]
    (Ω : Matrix (Fin T) (Fin T) ℝ) (hΩ : Ω.PosDef)
    {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (Y : α → EuclideanSpace ℝ (Fin T)) (β : ℝ)
    (hY : HasLaw Y (multivariateGaussian (toLp 2 (fun _ => β)) Ω) μ) :
    let ones := (1 : Fin T → ℝ)
    let d := ones ⬝ᵥ Ω⁻¹ *ᵥ ones
    let summary := correlatedFixedEffectSummary Ω hΩ
    let pooled := fun a => (summary (ofLp (Y a))).1
    0 < d ∧
      (∀ y : Fin T → ℝ, summary y = ((ones ⬝ᵥ Ω⁻¹ *ᵥ y) / d, d⁻¹)) ∧
      (∫ a, pooled a ∂μ) = β ∧
      Var[pooled; μ] = d⁻¹ ∧
      (β = 0 → HasLaw (fun a => pooled a / Real.sqrt (d⁻¹)) (gaussianReal 0 1) μ) ∧
      (∀ c : Fin T → ℝ, (∑ i, c i) = 1 →
        (∫ a, c ⬝ᵥ ofLp (Y a) ∂μ) = β ∧
          Var[pooled; μ] ≤ Var[fun a => c ⬝ᵥ ofLp (Y a); μ]) ∧
      (∀ (y : Fin T → ℝ) (b : ℝ),
        MetaMathlibExt.multivariateGaussianPDFReal (toLp 2 (b • ones)) Ω (toLp 2 y) ≤
          MetaMathlibExt.multivariateGaussianPDFReal
            (toLp 2 ((summary y).1 • ones)) Ω (toLp 2 y)) ∧
      (∀ v : Fin T → ℝ, Ω = Matrix.diagonal v → ∀ y : Fin T → ℝ,
        summary y = ((∑ i, inverseVarianceWeights v i * y i), (∑ i, (v i)⁻¹)⁻¹))

end WantedExt.Biology.CorrelatedFixedEffectMetaAnalysisWanted
