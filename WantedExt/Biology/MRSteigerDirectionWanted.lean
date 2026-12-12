/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.Moments.Covariance
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The MR Steiger test of causal direction

Let `g` be a SNP and `x, y` two quantitative traits that are causally related in one direction:
`x → y` through the linear model `y = β x + e`, where `g` affects `y` only through `x` and `e` is
independent of `g` and of `x` (no horizontal pleiotropy and no unmeasured `x`–`y` confounding).
`corr` is the population correlation. The page's proposition is the product identity
`ρ_gy = ρ_gx ρ_xy`, hence `|ρ_gy| ≤ |ρ_gx|`, strictly when `ρ_gx ≠ 0` and `|ρ_xy| < 1`.

The MR Steiger method tests `H₀ : |ρ_gx| = |ρ_gy|` on oriented traits: `x` is replaced by `s_x x`
and `y` by `s_y y`, with `s = -1` if the instrument correlation of the trait is negative and `1`
otherwise, so that both instrument correlations are nonnegative; the correlation of the oriented
traits is `ρ̃_xy = s_x s_y ρ_xy`. With Fisher's transformation of the (now nonnegative) instrument
correlations, the one-sample statistic (sample size `N`) is
`Z = (Z_gx - Z_gy) √(N - 3) / √(2 (1 - ρ̃_xy) h)` with `h = (1 - f r_m²) / (1 - r_m²)`,
`f = (1 - ρ̃_xy) / (2 (1 - r_m²))` and `r_m² = (ρ_gx² + ρ_gy²) / 2` (`oneSampleZ`), and the
two-sample statistic (sizes `N₁, N₂`) is `Z = (Z_gx - Z_gy) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`
(`twoSampleZ`). `Z > 0` supports `x → y` and `Z < 0` supports `y → x`. The null laws of these
statistics (asymptotic normality), the effect of horizontal pleiotropy, unmeasured confounding and
measurement error, the combination with an MR test and the use of several instruments are not
stated.

Source: G. Hemani, K. Tilling and G. Davey Smith, "Orienting the causal relationship between
imprecisely measured traits using GWAS summary data", PLoS Genetics 13 (2017), e1007081, Results
("Using MR Steiger to infer the direction of causality") and Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>.
-/

@[expose] public section

namespace WantedExt.Biology.MRSteigerDirectionWanted

open MeasureTheory ProbabilityTheory

/-- The population correlation `ρ_ab = cov(a, b) / (σ_a σ_b)` of two real random variables.

Source: derived here (the standard definition of the correlation used in Hemani, Tilling and Davey
Smith (2017), Results, <https://doi.org/10.1371/journal.pgen.1007081>); not a statement of the
source. -/
noncomputable def corr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (a b : Ω → ℝ) : ℝ :=
  covariance a b μ / (Real.sqrt (variance a μ) * Real.sqrt (variance b μ))

/-- Fisher's transformation `Z(ρ) = (1 / 2) log ((1 + ρ) / (1 - ρ))`.

Source: Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>. -/
noncomputable def fisherZ (ρ : ℝ) : ℝ := (1 / 2) * Real.log ((1 + ρ) / (1 - ρ))

/-- The orientation sign `s = -1` if the instrument correlation `ρ` of a trait is negative and `1`
otherwise.

Source: Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test") (the page's
orientation of the traits), <https://doi.org/10.1371/journal.pgen.1007081>. -/
noncomputable def orientationSign (ρ : ℝ) : ℝ := if ρ < 0 then -1 else 1

/-- The one-sample MR Steiger statistic of oriented traits, from the signed correlations `ρ_gx`,
`ρ_gy`, `ρ_xy` and the sample size `N`:
`Z = (Z_gx - Z_gy) √(N - 3) / √(2 (1 - ρ̃_xy) h)` with `ρ̃_xy = s_x s_y ρ_xy`,
`Z_g· = Fisher |ρ_g·|`, `r_m² = (ρ_gx² + ρ_gy²) / 2`, `f = (1 - ρ̃_xy) / (2 (1 - r_m²))` and
`h = (1 - f r_m²) / (1 - r_m²)`.

Source: Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"), the one-sample
statistic with the traits oriented as on the page, <https://doi.org/10.1371/journal.pgen.1007081>.
-/
noncomputable def oneSampleZ (N : ℕ) (ρgx ρgy ρxy : ℝ) : ℝ :=
  let ρ' := orientationSign ρgx * orientationSign ρgy * ρxy
  let rm2 := (ρgx ^ 2 + ρgy ^ 2) / 2
  let f := (1 - ρ') / (2 * (1 - rm2))
  let h := (1 - f * rm2) / (1 - rm2)
  (fisherZ |ρgx| - fisherZ |ρgy|) * Real.sqrt ((N : ℝ) - 3) / Real.sqrt (2 * (1 - ρ') * h)

/-- The two-sample MR Steiger statistic (independent correlations, e.g. GWAS summary data) with
sample sizes `N₁`, `N₂`: `Z = (Z_gx - Z_gy) / √(1 / (N₁ - 3) + 1 / (N₂ - 3))`.

Source: Hemani, Tilling and Davey Smith (2017), Methods ("MR causal test"),
<https://doi.org/10.1371/journal.pgen.1007081>. -/
noncomputable def twoSampleZ (N₁ N₂ : ℕ) (ρgx ρgy : ℝ) : ℝ :=
  (fisherZ |ρgx| - fisherZ |ρgy|) / Real.sqrt (1 / ((N₁ : ℝ) - 3) + 1 / ((N₂ : ℝ) - 3))

/-- **Correlation ordering and the oriented Steiger statistic** (Hemani, Tilling and Davey Smith).
Let `g, x, y, e` be square-integrable real random variables with positive variances of `g`, `x`
and `y`, `y = β x + e`, and `e` independent of `g` and of `x`.

1. `ρ_gy = ρ_gx ρ_xy`.
2. `|ρ_gy| ≤ |ρ_gx|`, strictly if `ρ_gx ≠ 0` and `|ρ_xy| < 1`.

For the statistics, with sample sizes above `3`, for correlations in `(-1, 1)` and a positive
standard-error denominator:

3. `oneSampleZ` and `twoSampleZ` are positive exactly when `|ρ_gx| > |ρ_gy|` and negative exactly
   when `|ρ_gx| < |ρ_gy|` (the sign rule for the direction).
4. When `ρ_gy ≠ 0`, the one-sample statistic is unchanged by recoding `y` as `-y` (`ρ_gy` and
   `ρ_xy` change sign), and when `ρ_gx ≠ 0` it is unchanged by recoding `x` as `-x`.

Source: Hemani, Tilling and Davey Smith (2017), Results ("Using MR Steiger to infer the direction
of causality") and Methods ("MR causal test"), <https://doi.org/10.1371/journal.pgen.1007081>;
item 4 is derived here from the orientation of the traits and is not stated in the source. -/
theorem_wanted mr_steiger_correlation_ordering {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (g x y e : Ω → ℝ) (β : ℝ)
    (hg : MemLp g 2 μ) (hx : MemLp x 2 μ) (he : MemLp e 2 μ)
    (hy : ∀ ω, y ω = β * x ω + e ω)
    (heg : IndepFun e g μ) (hex : IndepFun e x μ)
    (hvg : 0 < variance g μ) (hvx : 0 < variance x μ) (hvy : 0 < variance y μ) :
    corr μ g y = corr μ g x * corr μ x y ∧
    |corr μ g y| ≤ |corr μ g x| ∧
    (corr μ g x ≠ 0 → |corr μ x y| < 1 → |corr μ g y| < |corr μ g x|) ∧
    (∀ (N₁ N₂ : ℕ) (ρgx ρgy : ℝ), 3 < N₁ → 3 < N₂ → ρgx ∈ Set.Ioo (-1 : ℝ) 1 →
      ρgy ∈ Set.Ioo (-1 : ℝ) 1 →
      (0 < twoSampleZ N₁ N₂ ρgx ρgy ↔ |ρgy| < |ρgx|) ∧
      (twoSampleZ N₁ N₂ ρgx ρgy < 0 ↔ |ρgx| < |ρgy|)) ∧
    (∀ (N : ℕ) (ρgx ρgy ρxy : ℝ), 3 < N → ρgx ∈ Set.Ioo (-1 : ℝ) 1 → ρgy ∈ Set.Ioo (-1 : ℝ) 1 →
      ρxy ∈ Set.Ioo (-1 : ℝ) 1 →
      0 < 2 * (1 - orientationSign ρgx * orientationSign ρgy * ρxy) *
        ((1 - (1 - orientationSign ρgx * orientationSign ρgy * ρxy) /
              (2 * (1 - (ρgx ^ 2 + ρgy ^ 2) / 2)) * ((ρgx ^ 2 + ρgy ^ 2) / 2)) /
          (1 - (ρgx ^ 2 + ρgy ^ 2) / 2)) →
      (0 < oneSampleZ N ρgx ρgy ρxy ↔ |ρgy| < |ρgx|) ∧
      (oneSampleZ N ρgx ρgy ρxy < 0 ↔ |ρgx| < |ρgy|) ∧
      (ρgy ≠ 0 → oneSampleZ N ρgx (-ρgy) (-ρxy) = oneSampleZ N ρgx ρgy ρxy) ∧
      (ρgx ≠ 0 → oneSampleZ N (-ρgx) ρgy (-ρxy) = oneSampleZ N ρgx ρgy ρxy))

end WantedExt.Biology.MRSteigerDirectionWanted
