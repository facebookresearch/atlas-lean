/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Statistics.MetaAnalysis
public import MathlibExt.Probability.Distributions.ChiSquare
public import Mathlib.Probability.Distributions.Gamma
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.Basic

/-!
# Brown's method for combining dependent p-values

For one-sided p-values from `k` possibly dependent sources, Fisher's statistic keeps mean
`2k` while its variance gains a pairwise-covariance term; Brown's method matches these two
moments with a scaled chi-square null law, recovering Fisher's test under independence and
giving a more conservative upper tail under positive dependence.
-/

@[expose] public section

namespace WantedExt.Biology.StatisticalGenetics.BrownCombinationWanted

open MeasureTheory ProbabilityTheory MathlibExt.Probability.Statistics.MetaAnalysis

open scoped BigOperators ENNReal

/-- Brown's scale factor `c = v / (2 * m)` for a statistic with mean `m` and variance `v`.
Together with `brownDF`, it matches the first two moments of the scaled chi-square law
`c * χ²_f` to `m` and `v` (Brown 1975). -/
noncomputable def brownScale (m v : ℝ) : ℝ := v / (2 * m)

/-- Brown's degrees of freedom `f = 2 * m ^ 2 / v` for a statistic with mean `m` and
variance `v` (Brown 1975). This is real-valued and need not be an integer; the chi-square
law with real `f` degrees of freedom is the gamma law with shape `f / 2` and rate `1 / 2`. -/
noncomputable def brownDF (m v : ℝ) : ℝ := 2 * m ^ 2 / v

/-- Brown's combined p-value: the survival probability `Pr(χ²_f > x / c)` of the chi-square
law with real `f` degrees of freedom (the gamma law with shape `f / 2` and rate `1 / 2`)
above the scaled observation `x / c`, where `c = brownScale m v` and `f = brownDF m v`
(Brown 1975). Up to the scaling identity
`ProbabilityTheory.gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments`, this is the
survival function of the moment-fitted gamma law `gammaMeasureOfMoments m v` at `x`. -/
noncomputable def brownCombinedPValue (m v x : ℝ) : ℝ≥0∞ :=
  gammaMeasure (brownDF m v / 2) (1 / 2) (Set.Ioi (x / brownScale m v))

/-- Brown's fitted null law: the scaled chi-square law `c * χ²_f`, the image of the
chi-square law with real `f` degrees of freedom (the gamma law with shape `f / 2` and
rate `1 / 2`) under multiplication by `c = brownScale m v`, where `f = brownDF m v`
(Brown 1975). Up to the scaling identity
`ProbabilityTheory.gammaMeasure_map_const_mul_eq_gammaMeasureOfMoments`, this is the
moment-fitted gamma law `gammaMeasureOfMoments m v`. -/
noncomputable def brownFittedLaw (m v : ℝ) : Measure ℝ :=
  (gammaMeasure (brownDF m v / 2) (1 / 2)).map (fun x => brownScale m v * x)

/-- **Brown's method for combining dependent p-values.** Let `p₁, …, pₖ` be one-sided
p-values for the same gene from `k ≥ 1` sources, each uniform on `[0, 1]` under the null
but possibly dependent, and let `X = fisherStatistic p` be Fisher's statistic. Then
`E X = 2k` and `Var X = 4k + 2 * ∑_{i<j} Cov(-2 log pᵢ, -2 log pⱼ)`. With independent
sources, Brown's parameters recover Fisher's test (`c = 1`, `f = 2k`, `X ~ χ²_{2k}`, and
the combined p-value is the `χ²_{2k}` survival function). Whenever `Var X > 0`, the
fitted law `brownFittedLaw (E X) (Var X)` is a probability law with mean `E X` and
variance `Var X`. Positive total pairwise covariance gives a more dispersed null law
with the same mean (`4k < Var X`, `c > 1`, `f < 2k`), hence a larger, more conservative
p-value in the upper tail.

The probability-space hypothesis is a standard condition the page omits; the interval
endpoints are null, so uniformity on `[0, 1]` is uniformity on `(0, 1)`. The marginal
law `-2 log U ~ χ²₂` is
`MathlibExt.Probability.Statistics.MetaAnalysis.hasLaw_neg_two_mul_log_uniform`, which
also gives the square-integrability of each `-2 log pᵢ`. Estimation of the covariances
from empirical covariation across genes is a statistical remark, not formalized here.

Sources: M. B. Brown, "A method for combining non-independent, one-sided tests of
significance", Biometrics 31 (1975) 987–992, https://doi.org/10.2307/2529826;
M. Paczkowska et al., "Integrative pathway enrichment analysis of multivariate omics
data", Nature Communications 11 (2020), Methods ("ActivePathways"),
https://doi.org/10.1038/s41467-019-13983-9. -/
theorem_wanted brown_combination {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {k : ℕ} (hk : 0 < k)
    {p : Fin k → Ω → ℝ}
    (hlaw : ∀ i, HasLaw (p i) (volume.restrict (Set.Icc (0 : ℝ) 1)) μ) :
    (∫ ω, fisherStatistic (fun i => p i ω) ∂μ = 2 * (k : ℝ)) ∧
    (Var[fun ω => fisherStatistic (fun i => p i ω); μ] =
      4 * (k : ℝ) + 2 * ∑ i : Fin k, ∑ j : Fin k,
        if i < j then cov[fun ω => -2 * Real.log (p i ω),
          fun ω => -2 * Real.log (p j ω); μ] else 0) ∧
    (iIndepFun p μ →
      brownScale (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) = 1 ∧
      brownDF (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) = 2 * (k : ℝ) ∧
      HasLaw (fun ω => fisherStatistic fun i => p i ω)
        (chiSquareMeasure (2 * k)) μ) ∧
    (∀ x : ℝ, brownCombinedPValue (2 * (k : ℝ)) (4 * (k : ℝ)) x =
      chiSquareSurvival (2 * k) x) ∧
    (0 < Var[fun ω => fisherStatistic (fun i => p i ω); μ] →
      0 < brownScale (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) ∧
      0 < brownDF (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) ∧
      IsProbabilityMeasure (brownFittedLaw
        (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ])) ∧
      ∫ x, x ∂(brownFittedLaw (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ])) =
        ∫ ω, fisherStatistic (fun i => p i ω) ∂μ ∧
      variance id (brownFittedLaw (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ])) =
        Var[fun ω => fisherStatistic (fun i => p i ω); μ]) ∧
    (0 < (∑ i : Fin k, ∑ j : Fin k, if i < j then cov[fun ω => -2 * Real.log (p i ω),
        fun ω => -2 * Real.log (p j ω); μ] else 0) →
      4 * (k : ℝ) < Var[fun ω => fisherStatistic (fun i => p i ω); μ] ∧
      1 < brownScale (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) ∧
      brownDF (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
        (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) < 2 * (k : ℝ) ∧
      ∀ᶠ x in Filter.atTop, chiSquareSurvival (2 * k) x <
        brownCombinedPValue (∫ ω, fisherStatistic (fun i => p i ω) ∂μ)
          (Var[fun ω => fisherStatistic (fun i => p i ω); μ]) x)

end WantedExt.Biology.StatisticalGenetics.BrownCombinationWanted
