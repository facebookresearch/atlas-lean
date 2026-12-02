/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.DerSimonianLaird

/-!
# Bias of the DerSimonian–Laird moment estimators

On a probability space, let `k ≥ 2` studies have known sampling variances `v_i > 0`,
between-study variance `Δ² ≥ 0`, and observations `y_i = m + δ_i + e_i` for `m : ℝ`. All study
effects `δ_i` and sampling errors `e_i` are square integrable and centered, with variances `Δ²`
and `v_i` respectively, and every distinct pair is uncorrelated. Equating Cochran's `Q` to its
expectation gives an unbiased untruncated estimator of `Δ²`. Taking its maximum with zero
makes it nonnegative pointwise and can only increase its expectation.

## References

* Rebecca DerSimonian and Nan Laird, *Meta-Analysis in Clinical Trials*, Controlled Clinical Trials
  7 (1986), 177–188, “Estimation and Computation” (pp. 182–183), the unnumbered moment-estimator
  formula. The expectation comparison is a consequence of the moment equation and truncation.
* `MathlibExt.Probability.Statistics.DerSimonianLaird`, `integral_cochranQ` for the expectation
  identity and positivity of the moment scale.
-/

public section

namespace MathlibExt.Probability.Statistics.MetaAnalysis

open MeasureTheory ProbabilityTheory
open WantedExt.Probability.Statistics.DerSimonianLairdWanted

variable {k : ℕ}

/-- **Bias of the moment estimators under the random-effects model.** Under the hypotheses
of `integral_cochranQ` (probability measure `μ`, `k ≥ 2`, sampling variances `v_i > 0`,
`Δ² ≥ 0`, `y_i = m + δ_i + e_i` with `RandomEffectsModel μ δ e v Δsq`), the untruncated
estimator `(Q - (k - 1)) / (S₁ - S₂ / S₁)` has expectation `Δ²`, the DerSimonian–Laird estimator
`Δ̂²` is nonnegative, and `E Δ̂² ≥ Δ²`.

Sources: R. DerSimonian and N. Laird, "Meta-analysis in clinical trials", Control. Clin. Trials 7
(1986) 177–188, p. 183. -/
theorem momentEstimator_unbiased_dlEstimator_bias_of_randomEffectsModel
    {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hk : 2 ≤ k) (v : Fin k → ℝ) (hv : ∀ i, 0 < v i)
    (Δsq m : ℝ) (hΔ : 0 ≤ Δsq) (δ e : Fin k → Ω → ℝ)
    (hmodel : RandomEffectsModel μ δ e v Δsq) :
    ∫ ω, momentEstimator v (fun i => m + δ i ω + e i ω) ∂μ = Δsq ∧
      (∀ ω, 0 ≤ dlEstimator v (fun i => m + δ i ω + e i ω)) ∧
      Δsq ≤ ∫ ω, dlEstimator v (fun i => m + δ i ω + e i ω) ∂μ := by
  obtain ⟨hscale, hmeanQ⟩ := integral_cochranQ μ hk v hv Δsq m hΔ δ e hmodel
  let Y (ω : Ω) (i : Fin k) := m + δ i ω + e i ω
  have hY (i : Fin k) : MemLp (fun ω => Y ω i) 2 μ :=
    ((memLp_const m).add (hmodel.memLp_δ i)).add (hmodel.memLp_e i)
  have hcenter : MemLp (fun ω => ∑ j, inverseVarianceWeights v j * Y ω j) 2 μ :=
    memLp_finsetSum Finset.univ fun j _ => (hY j).const_mul (inverseVarianceWeights v j)
  have hQ : Integrable (fun ω => cochranQ v (Y ω)) μ := by
    unfold cochranQ
    exact integrable_finsetSum _ fun i _ => ((hY i).sub hcenter).integrable_sq.const_mul (v i)⁻¹
  have hconst : Integrable (fun _ : Ω => (k : ℝ) - 1) μ := integrable_const _
  have hmoment : Integrable (fun ω => momentEstimator v (Y ω)) μ :=
    (hQ.sub hconst).div_const _
  have hmean : (∫ ω, momentEstimator v (Y ω) ∂μ) = Δsq := by
    simp only [momentEstimator, integral_div, integral_sub hQ hconst, integral_const,
      probReal_univ, one_smul]
    rw [show (∫ ω, cochranQ v (Y ω) ∂μ) = _ from hmeanQ, add_sub_cancel_left,
      mul_div_cancel_right₀ _ hscale.ne']
  refine ⟨hmean, fun ω => le_max_left 0 (momentEstimator v (Y ω)), ?_⟩
  rw [← hmean]
  exact integral_mono hmoment ((integrable_const 0).sup hmoment) fun ω =>
    le_max_right 0 (momentEstimator v (Y ω))

end MathlibExt.Probability.Statistics.MetaAnalysis
