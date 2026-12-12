/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Ecology.MoranEffect
public import Domains.Biology.StatisticalGenetics.MendelianRandomization
public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.CDF

/-!
# The MR Steiger test of causal direction

Let `g` be a SNP and `x, y` two quantitative traits that are causally related in one direction:
`x → y` through the linear model `y = α + β x + e` (the library's `LinearMomentModel`, with the
instrument `g`, the exposure `x`, the outcome `y` and the residual `e`), where `g` affects `y`
only through `x` and `e` is independent of `g` and of `x` (no horizontal pleiotropy and no
unmeasured `x`–`y` confounding). The page's proposition is the product identity
`ρ_gy = ρ_gx ρ_xy`, hence `|ρ_gy| ≤ |ρ_gx|`, strictly when `ρ_gx ≠ 0` and `|ρ_xy| < 1`.

The MR Steiger method tests `H₀ : |ρ_gx| = |ρ_gy|` on oriented traits: `x` is replaced by `s_x x`
and `y` by `s_y y`, with `s = -1` if the instrument correlation of the trait is negative and `1`
otherwise, so that both instrument correlations are nonnegative; the correlation of the oriented
traits is `ρ̃_xy = s_x s_y ρ_xy`. With Fisher's transformation `Z = artanh` of the (now
nonnegative) instrument correlations, the one-sample statistic (sample size `N`) is
`Z = (Z_gx - Z_gy) √(N - 3) / √(2 (1 - ρ̃_xy) h)` with `h = (1 - f r_m²) / (1 - r_m²)`,
`f = (1 - ρ̃_xy) / (2 (1 - r_m²))` and `r_m² = (ρ_gx² + ρ_gy²) / 2` (`oneSampleZ`), and the
two-sample statistic (sizes `N₁, N₂`) is `Z = (Z_gx - Z_gy) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`
(`twoSampleZ`). `Z > 0` supports `x → y` and `Z < 0` supports `y → x`, with `p_Steiger` from the
normal reference (read here as the two-sided p-value `pSteiger`).

The null law of the raw estimator (the statistic computed from sample correlations) is not stated.
What is stated is the null law in an explicit Gaussian working approximation, which is not the raw
estimator: the Fisher transforms of the sample correlations are taken to be Gaussian with the
classical large-sample means and (co)variances. For two independent samples the two transforms are
independent Gaussians with variances `1 / (N₁ - 3)` and `1 / (N₂ - 3)`; for one sample they are
jointly Gaussian with variance `1 / (N - 3)` and the large-sample covariance
`ψ / ((N - 3) (1 - ρ²)²)`, `ψ = ρ_xy (1 - 2 ρ²) - (ρ² / 2) (1 - 2 ρ² - ρ_xy²)`, of the Fisher
transforms of two correlations that share a variable and have the common value `ρ`. The common
null correlation is required to be positive (the sign is the known population orientation): when
it is zero the oriented statistics have a different, non-normal limit. The effect of horizontal
pleiotropy, unmeasured confounding and measurement error, the combination with an MR test and
the use of several instruments are not stated.

Source: G. Hemani, K. Tilling and G. Davey Smith, "Orienting the causal relationship between
imprecisely measured traits using GWAS summary data", PLoS Genetics 13 (2017), e1007081, Results
("Using MR Steiger to infer the direction of causality"), Methods ("MR causal test") and S2 Text,
<https://doi.org/10.1371/journal.pgen.1007081>. The source gives the statistics with signed
correlations throughout and never orients the traits; the oriented, absolute-value forms are the
page's correction of the source's formulas. The source cites Steiger (1980) for the one-sample
statistic; that paper was not read.
-/

@[expose] public section

namespace WantedExt.Biology.MRSteigerDirectionWanted

open MeasureTheory ProbabilityTheory
open MathlibExt.Biology.StatisticalGenetics.MendelianRandomization
open WantedExt.Biology.Ecology.MoranEffectWanted (correlation)

/-- The orientation sign `s = -1` if the instrument correlation `ρ` of a trait is negative and `1`
otherwise.

Source: the page's orientation of the traits; the source (Hemani, Tilling and Davey Smith (2017),
Methods ("MR causal test"), <https://doi.org/10.1371/journal.pgen.1007081>) does not orient the
traits. -/
noncomputable def orientationSign (ρ : ℝ) : ℝ := if ρ < 0 then -1 else 1

/-- The one-sample MR Steiger statistic of oriented traits, from the signed correlations `ρ_gx`,
`ρ_gy`, `ρ_xy` and the sample size `N`:
`Z = (Z_gx - Z_gy) √(N - 3) / √(2 (1 - ρ̃_xy) h)` with `ρ̃_xy = s_x s_y ρ_xy`,
`Z_g· = artanh |ρ_g·|`, `r_m² = (ρ_gx² + ρ_gy²) / 2`, `f = (1 - ρ̃_xy) / (2 (1 - r_m²))` and
`h = (1 - f r_m²) / (1 - r_m²)`.

Source: the page's corrected one-sample statistic (absolute-value instrument correlations and
oriented traits); the source (Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>) prints it with signed correlations. -/
noncomputable def oneSampleZ (N : ℕ) (ρgx ρgy ρxy : ℝ) : ℝ :=
  let ρ' := orientationSign ρgx * orientationSign ρgy * ρxy
  let rm2 := (ρgx ^ 2 + ρgy ^ 2) / 2
  let f := (1 - ρ') / (2 * (1 - rm2))
  let h := (1 - f * rm2) / (1 - rm2)
  (Real.artanh |ρgx| - Real.artanh |ρgy|) * Real.sqrt ((N : ℝ) - 3) /
    Real.sqrt (2 * (1 - ρ') * h)

/-- The two-sample MR Steiger statistic (independent correlations, e.g. GWAS summary data) with
sample sizes `N₁`, `N₂`:
`Z = (Z_gx - Z_gy) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`, `Z_g· = artanh |ρ_g·|`.

Source: the page's corrected two-sample statistic (absolute-value instrument correlations); the
source (Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>) prints it with signed correlations. -/
noncomputable def twoSampleZ (N₁ N₂ : ℕ) (ρgx ρgy : ℝ) : ℝ :=
  (Real.artanh |ρgx| - Real.artanh |ρgy|) / Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3))

/-- The two-sided p-value of the normal reference for a value `Z` of a Steiger statistic,
`p = 2 (1 - Φ (|Z|))`.

Source: introduced here as the reading of "`p_Steiger` from the normal reference" on the page; the
source (Hemani, Tilling and Davey Smith (2017), <https://doi.org/10.1371/journal.pgen.1007081>)
does not define it more precisely. -/
noncomputable def pSteiger (Z : ℝ) : ℝ := 2 * (1 - cdf (gaussianReal 0 1) |Z|)

/-- The large-sample covariance factor of the Fisher transforms of two correlations that share a
variable and have the common value `ρ`, when the correlation of the two other variables is `ρ_xy`:
`c = ψ / (1 - ρ²)²` with `ψ = ρ_xy (1 - 2 ρ²) - (ρ² / 2) (1 - 2 ρ² - ρ_xy²)`.

Source: the large-sample covariance of dependent correlations (Steiger (1980), not read); used
here only inside the working model. -/
noncomputable def workingCov (ρ ρxy : ℝ) : ℝ :=
  (ρxy * (1 - 2 * ρ ^ 2) - ρ ^ 2 / 2 * (1 - 2 * ρ ^ 2 - ρxy ^ 2)) / (1 - ρ ^ 2) ^ 2

/-- **Correlation ordering, the oriented Steiger statistics and their null laws in a Gaussian
working model.**

Population part. Let `M` be a `LinearMomentModel` (instrument `g`, exposure `x`, outcome `y = α +
β x + u`, residual `u`), with `u` independent of `g` and of `x`.

1. `ρ_gy = ρ_gx ρ_xy`.
2. `|ρ_gy| ≤ |ρ_gx|`, strictly if `ρ_gx ≠ 0` and `|ρ_xy| < 1`.

Statistics. For sample sizes above `3`, correlations in `(-1, 1)` and a positive standard-error
denominator:

3. `oneSampleZ` and `twoSampleZ` are positive exactly when `|ρ_gx| > |ρ_gy|` and negative exactly
   when `|ρ_gx| < |ρ_gy|`.
4. When both estimated instrument correlations are nonnegative, `twoSampleZ` is the difference of
   the Fisher transforms divided by the standard error.
5. The one-sample statistic is unchanged by recoding `y` as `-y` when `ρ_gy ≠ 0`, and by recoding
   `x` as `-x` when `ρ_gx ≠ 0`. The source does not state or prove this.

Null laws, in the Gaussian working model (not the raw estimator), for a common null correlation
`0 < ρ < 1`:

6. (two samples) If `G₁, G₂` are independent standard normal variables, `U = artanh ρ + G₁ /
   √(N₁ - 3)` and `V = artanh ρ + G₂ / √(N₂ - 3)`, then `(U - V) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`
   has the law `N(0, 1)`, and `pSteiger` of it is uniform on `[0, 1]`.
7. (one sample) If `G₁, G₂` are independent standard normal variables, the correlation matrix of
   the three traits is positive definite, `|c| < 1` for `c = workingCov ρ ρ_xy`, `U = artanh ρ +
   G₁ / √(N - 3)` and `V = artanh ρ + (c G₁ + √(1 - c²) G₂) / √(N - 3)`, then
   `(U - V) √(N - 3) / √(2 (1 - ρ_xy) h)`, with `h` the population value of the statistic's
   factor, has the law `N(0, 1)`, and `pSteiger` of it is uniform on `[0, 1]`.

Source: Hemani, Tilling and Davey Smith (2017), Results ("Using MR Steiger to infer the direction
of causality"), Methods ("MR causal test") and S2 Text (the product identity and the ordering),
<https://doi.org/10.1371/journal.pgen.1007081>. The source does not state or prove items 3–7; the
working model of items 6 and 7 is introduced here. -/
theorem_wanted mr_steiger_correlation_ordering {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (M : LinearMomentModel μ)
    (hu_g : IndepFun M.residual M.instrument μ) (hu_x : IndepFun M.residual M.exposure μ) :
    correlation M.instrument M.outcome μ =
        correlation M.instrument M.exposure μ * correlation M.exposure M.outcome μ ∧
    |correlation M.instrument M.outcome μ| ≤ |correlation M.instrument M.exposure μ| ∧
    (correlation M.instrument M.exposure μ ≠ 0 → |correlation M.exposure M.outcome μ| < 1 →
      |correlation M.instrument M.outcome μ| < |correlation M.instrument M.exposure μ|) ∧
    (∀ (N₁ N₂ : ℕ) (ρgx ρgy : ℝ), 3 < N₁ → 3 < N₂ → ρgx ∈ Set.Ioo (-1 : ℝ) 1 →
      ρgy ∈ Set.Ioo (-1 : ℝ) 1 →
      (0 < twoSampleZ N₁ N₂ ρgx ρgy ↔ |ρgy| < |ρgx|) ∧
      (twoSampleZ N₁ N₂ ρgx ρgy < 0 ↔ |ρgx| < |ρgy|) ∧
      (0 ≤ ρgx → 0 ≤ ρgy → twoSampleZ N₁ N₂ ρgx ρgy =
        (Real.artanh ρgx - Real.artanh ρgy) /
          Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3)))) ∧
    (∀ (N : ℕ) (ρgx ρgy ρxy : ℝ), 3 < N → ρgx ∈ Set.Ioo (-1 : ℝ) 1 → ρgy ∈ Set.Ioo (-1 : ℝ) 1 →
      ρxy ∈ Set.Ioo (-1 : ℝ) 1 →
      0 < 2 * (1 - orientationSign ρgx * orientationSign ρgy * ρxy) *
        ((1 - (1 - orientationSign ρgx * orientationSign ρgy * ρxy) /
              (2 * (1 - (ρgx ^ 2 + ρgy ^ 2) / 2)) * ((ρgx ^ 2 + ρgy ^ 2) / 2)) /
          (1 - (ρgx ^ 2 + ρgy ^ 2) / 2)) →
      (0 < oneSampleZ N ρgx ρgy ρxy ↔ |ρgy| < |ρgx|) ∧
      (oneSampleZ N ρgx ρgy ρxy < 0 ↔ |ρgx| < |ρgy|) ∧
      (ρgy ≠ 0 → oneSampleZ N ρgx (-ρgy) (-ρxy) = oneSampleZ N ρgx ρgy ρxy) ∧
      (ρgx ≠ 0 → oneSampleZ N (-ρgx) ρgy (-ρxy) = oneSampleZ N ρgx ρgy ρxy)) ∧
    (∀ (N₁ N₂ : ℕ) (ρ : ℝ) (G₁ G₂ : Ω → ℝ), 3 < N₁ → 3 < N₂ → 0 < ρ → ρ < 1 →
      HasLaw G₁ (gaussianReal 0 1) μ → HasLaw G₂ (gaussianReal 0 1) μ → IndepFun G₁ G₂ μ →
      HasLaw (fun ω =>
        ((Real.artanh ρ + G₁ ω / Real.sqrt ((N₁ : ℝ) - 3)) -
          (Real.artanh ρ + G₂ ω / Real.sqrt ((N₂ : ℝ) - 3))) /
            Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3))) (gaussianReal 0 1) μ ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1,
        μ.real {ω | pSteiger (((Real.artanh ρ + G₁ ω / Real.sqrt ((N₁ : ℝ) - 3)) -
          (Real.artanh ρ + G₂ ω / Real.sqrt ((N₂ : ℝ) - 3))) /
            Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3))) ≤ a} = a) ∧
    (∀ (N : ℕ) (ρ ρxy : ℝ) (G₁ G₂ : Ω → ℝ), 3 < N → 0 < ρ → ρ < 1 → ρxy ∈ Set.Ioo (-1 : ℝ) 1 →
      0 < 1 + 2 * ρ ^ 2 * ρxy - 2 * ρ ^ 2 - ρxy ^ 2 → |workingCov ρ ρxy| < 1 →
      HasLaw G₁ (gaussianReal 0 1) μ → HasLaw G₂ (gaussianReal 0 1) μ → IndepFun G₁ G₂ μ →
      HasLaw (fun ω =>
        ((Real.artanh ρ + G₁ ω / Real.sqrt ((N : ℝ) - 3)) -
          (Real.artanh ρ + (workingCov ρ ρxy * G₁ ω +
            Real.sqrt (1 - workingCov ρ ρxy ^ 2) * G₂ ω) / Real.sqrt ((N : ℝ) - 3))) *
          Real.sqrt ((N : ℝ) - 3) /
            Real.sqrt (2 * (1 - ρxy) *
              ((1 - (1 - ρxy) / (2 * (1 - ρ ^ 2)) * ρ ^ 2) / (1 - ρ ^ 2))))
        (gaussianReal 0 1) μ ∧
      ∀ a ∈ Set.Icc (0 : ℝ) 1,
        μ.real {ω | pSteiger (((Real.artanh ρ + G₁ ω / Real.sqrt ((N : ℝ) - 3)) -
          (Real.artanh ρ + (workingCov ρ ρxy * G₁ ω +
            Real.sqrt (1 - workingCov ρ ρxy ^ 2) * G₂ ω) / Real.sqrt ((N : ℝ) - 3))) *
          Real.sqrt ((N : ℝ) - 3) /
            Real.sqrt (2 * (1 - ρxy) *
              ((1 - (1 - ρxy) / (2 * (1 - ρ ^ 2)) * ρ ^ 2) / (1 - ρ ^ 2)))) ≤ a} = a)

end WantedExt.Biology.MRSteigerDirectionWanted
