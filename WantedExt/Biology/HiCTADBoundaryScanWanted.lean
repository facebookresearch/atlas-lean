/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.HiCTADBoundaryScan
public import MathlibExt.Probability.Distributions.ChiSquare
public import MathlibExt.Probability.Distributions.NegativeBinomialMeasure
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.IdentDistrib
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.Covariance

/-!
# Limit theorems for the likelihood-ratio scan of a TAD boundary

H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, *Deciphering hierarchical organization of topologically
associated domains through change-point testing*, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorems 1 and 2.

The counts form an array `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, of independent random variables; the
diagonal block of size `n` uses the entries with `1 ≤ i ≤ j ≤ n` (`upperTriangle n`). The
boundaries `m n` satisfy `m n / n → t` with `0 < t < 1`. The statistics `glrStatistic`,
`scanStatistic` and `maxScanStatistic` are those of `Domains.Biology.Omics.HiCTADBoundaryScan`,
with the null variance `σ₀²` of the counts in place of `σ2`.

The Gaussian random field of Theorem 2 is encoded as a random set function `W` on the Borel
subsets `D` of the unit triangle `B`: the family `(W D)` is a Gaussian process with mean `0` and
covariance `Cov(W D, W D') = |D ∩ D'|` (Lebesgue area), and `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. The limit of `Z_m` is
`g_t = limitScan W t`.

* `tendstoInMeasure_glrStatistic_sub_scanStatistic` (Theorem 1): for independent negative binomial
  counts with size `r > 0` and mean `μ₀ > 0`, `GLR_{NB,m} - Z_m → 0` in probability, where `Z_m`
  uses the null variance `σ₀² = μ₀ + μ₀² / r`.
* `tendstoInDistribution_two_mul_scanStatistic` (Theorem 1): for independent identically
  distributed counts with finite second moment and positive variance `σ₀²`, `2 Z_m` converges in
  distribution to the chi-square law with `2` degrees of freedom.
* `tendstoInDistribution_scanStatistic_limitScan` (Theorem 2): under the same counts, `Z_m`
  converges in distribution to `g_t`.
* `tendstoInDistribution_maxScanStatistic` (Theorem 2): if the minimal domain sizes `ξ n` satisfy
  `ξ n / n → δ` with `0 < δ < 1/2`, the maximum `Z̃` of `Z_m` over `ξ n < m ≤ n - ξ n` converges in
  distribution to `sup_{δ < s < 1 - δ} g_s`.

The exact statements behind both theorems (the log-likelihood-ratio form of `GLR_{NB,m}`, the
between-block form of `Z_m` and the limits of its weights) are proved in
`Domains.Biology.Omics.HiCTADBoundaryScan`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology

namespace WantedExt.Biology.HiCTADBoundaryScanWanted

open Domains.Biology.Omics.HiCTADBoundaryScan

/-- **Asymptotic equivalence of the negative binomial GLR and the scan statistic.** Let `P` be a
probability measure, `r > 0` a size, `μ₀ > 0` a mean and `0 < t < 1`. Let `X (i, j)`,
`(i, j) ∈ ℕ × ℕ`, be measurable, independent counts, each with the negative binomial law of size
`r` and mean `μ₀`. Let the boundaries `m n` satisfy `m n / n → t`. Then
`GLR_{NB,m n} - Z_{m n} → 0` in `P`-probability, where `Z_{m n}` uses the null variance
`σ₀² = μ₀ + μ₀² / r`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1 and display (1). -/
public theorem_wanted tendstoInMeasure_glrStatistic_sub_scanStatistic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {r μ₀ t : ℝ} (hr : 0 < r) (hμ₀ : 0 < μ₀) (ht₀ : 0 < t) (ht₁ : t < 1)
    (X : ℕ × ℕ → Ω → ℕ) (hX : ∀ p, Measurable (X p)) (hind : iIndepFun X P)
    (hlaw : ∀ p, HasLaw (X p) (negBinomialMeasure r μ₀) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t)) :
    TendstoInMeasure P
      (fun n ω => glrStatistic r (fun p => (X p ω : ℝ)) n (m n) -
        scanStatistic (fun p => (X p ω : ℝ)) n (m n) (μ₀ + μ₀ ^ 2 / r))
      atTop (fun _ => 0)

/-- **Chi-square limit of the scan statistic.** Let `P` be a probability measure and
`0 < t < 1`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`. Let
the boundaries `m n` satisfy `m n / n → t`, and let `Y` have the chi-square law with `2` degrees
of freedom under a probability measure `P'`. Then `2 Z_{m n}`, with null variance `σ₀²`,
converges in distribution to `Y`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 1, display (1) and the remark
after it on the chi-square law. -/
public theorem_wanted tendstoInDistribution_two_mul_scanStatistic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P'] (Y : Ω' → ℝ)
    (hY : HasLaw Y (chiSquareMeasure 2) P') :
    TendstoInDistribution
      (fun n ω => 2 * scanStatistic (fun p => X p ω) n (m n) (variance (X (1, 1)) P))
      atTop Y (fun _ => P) P'

/-- **Gaussian-field limit of the scan statistic.** Let `P` be a probability measure and
`0 < t < 1`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`, and
let the boundaries `m n` satisfy `m n / n → t`. Let `W` be a random set function under a
probability measure `P'` such that `(W D)`, over measurable `D ⊆ B`, is a Gaussian process with
mean `0` and covariance `Cov(W D, W D') = |D ∩ D'|`, and such that `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. Then `Z_{m n}`, with null
variance `σ₀²`, converges in distribution to `g_t = limitScan W t`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Theorem 2, display of `g_t`. -/
public theorem_wanted tendstoInDistribution_scanStatistic_limitScan
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {t : ℝ}
    (ht₀ : 0 < t) (ht₁ : t < 1) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (m : ℕ → ℕ) (hm : Tendsto (fun n => (m n : ℝ) / n) atTop (𝓝 t))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) P')
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂P' = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') P' = volume.real (D ∩ D'))
    (hcont₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hcont₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω)
      (Set.Icc 0 1)) :
    TendstoInDistribution
      (fun n ω => scanStatistic (fun p => X p ω) n (m n) (variance (X (1, 1)) P))
      atTop (fun ω => limitScan (fun D => W D ω) t) (fun _ => P) P'

/-- **Gaussian-field limit of the maximal scan statistic.** Let `P` be a probability measure and
`0 < δ < 1/2`. Let `X (i, j)`, `(i, j) ∈ ℕ × ℕ`, be measurable, independent real counts, each
distributed as `X (1, 1)`, with `X (1, 1)` square integrable and of positive variance `σ₀²`, and
let the minimal domain sizes `ξ n` satisfy `ξ n / n → δ`. Let `W` be a random set function under
a probability measure `P'` such that `(W D)`, over measurable `D ⊆ B`, is a Gaussian process with
mean `0` and covariance `Cov(W D, W D') = |D ∩ D'|`, and such that `s ↦ W Ã₁(s)` and
`s ↦ W (Ã₁(s) ∪ R̃(s))` are continuous on `[0, 1]` for every outcome. Then the maximum `Z̃` of
`Z_m` over `ξ n < m ≤ n - ξ n`, with null variance `σ₀²`, converges in distribution to
`sup_{δ < s < 1 - δ} g_s`, where `g_s = limitScan W s`.

Source: H. Xing, Y. Wu, M. Q. Zhang and Y. Chen, BMC Bioinformatics 22 (2021), 183, Methods,
"Generalized likelihood-ratio test for change-points", Definition 1 with display (2) and
Theorem 2, display of `g_δ`. -/
public theorem_wanted tendstoInDistribution_maxScanStatistic
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {δ : ℝ}
    (hδ₀ : 0 < δ) (hδ₁ : δ < 1 / 2) (X : ℕ × ℕ → Ω → ℝ) (hX : ∀ p, Measurable (X p))
    (hind : iIndepFun X P) (hident : ∀ p, IdentDistrib (X p) (X (1, 1)) P P)
    (hL2 : MemLp (X (1, 1)) 2 P) (hvar : 0 < variance (X (1, 1)) P)
    (ξ : ℕ → ℕ) (hξ : Tendsto (fun n => (ξ n : ℝ) / n) atTop (𝓝 δ))
    {Ω' : Type*} [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (W : Set (ℝ × ℝ) → Ω' → ℝ)
    (hW : IsGaussianProcess
      (fun D : {D : Set (ℝ × ℝ) // MeasurableSet D ∧ D ⊆ limitTriangle} => W D.1) P')
    (hmean : ∀ D, MeasurableSet D → D ⊆ limitTriangle → ∫ ω, W D ω ∂P' = 0)
    (hcov : ∀ D D', MeasurableSet D → D ⊆ limitTriangle → MeasurableSet D' →
      D' ⊆ limitTriangle → covariance (W D) (W D') P' = volume.real (D ∩ D'))
    (hcont₁ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s) ω) (Set.Icc 0 1))
    (hcont₂ : ∀ ω, ContinuousOn (fun s => W (limitFirstDomain s ∪ limitCrossRect s) ω)
      (Set.Icc 0 1)) :
    TendstoInDistribution
      (fun n ω => maxScanStatistic (fun p => X p ω) n (ξ n) (variance (X (1, 1)) P))
      atTop (fun ω => sSup ((fun s => limitScan (fun D => W D ω) s) '' Set.Ioo δ (1 - δ)))
      (fun _ => P) P'

end WantedExt.Biology.HiCTADBoundaryScanWanted
