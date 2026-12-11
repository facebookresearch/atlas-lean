/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.Independence.Basic

/-!
# Effect-size prior calibrated by the proportion of variance explained
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

namespace WantedExt.Biology.PVECalibratedEffectSizePriorWanted

/-- Empirical variance of a centered covariate, with divisor equal to the sample size. -/
noncomputable def covariateVariance {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (j : Fin p) : ℝ :=
  (∑ i, X i j ^ 2) / n

/-- Total empirical variance of the included covariates. -/
noncomputable def includedVariance {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (γ : Fin p → Bool) : ℝ :=
  ∑ j, if γ j then covariateVariance X j else 0

/-- Variance of the genetic predictor relative to the residual variance. -/
noncomputable def relativeGeneticVariance {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ)
    (β : Fin p → ℝ) (τ : ℝ) : ℝ :=
  (∑ i, (X.mulVec β i) ^ 2) / n * τ

/-- Proportion of variance explained by the genetic predictor. -/
noncomputable def proportionVarianceExplained {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (β : Fin p → ℝ) (τ : ℝ) : ℝ :=
  relativeGeneticVariance X β τ / (1 + relativeGeneticVariance X β τ)

/-- The effect-scale variance calibrated by a value $h$ of the variance-ratio proxy: $h/(1-h)$
divided by the included variance $S$ (`includedVariance X γ`), with real division (so the value is
$0$ when $h = 1$ or $S = 0$). -/
noncomputable def calibratedEffectVariance {n p : ℕ}
    (X : Matrix (Fin n) (Fin p) ℝ) (γ : Fin p → Bool) (h : ℝ) : ℝ :=
  h / (1 - h) / includedVariance X γ

/-- The function $z \mapsto (1 + z)^{-2}$ for $z > 0$, and $0$ otherwise. That it is the density of
$h/(1-h)$ for $h$ uniform on $(0, 1)$ is stated by `pve_calibrated_effect_size_prior`, not
proved here. -/
noncomputable def uniformOddsDensity (z : ℝ) : ℝ≥0∞ :=
  if 0 < z then ENNReal.ofReal ((1 + z) ^ 2)⁻¹ else 0

/-- The independent Gaussian effect prior with effect-scale variance $\sigma_a^2$ has expected
relative genetic variance $\sigma_a^2 S$, where $S$ is the included variance
(`includedVariance X γ`). Calibrating its ratio to total expected variance by $h \in (0,1)$ gives
effect-scale variance $\frac{h}{1-h}\cdot\frac{1}{S}$.
An independent uniform prior on $h$ induces this conditional effect-scale prior,
with smaller per-effect variance when total included covariate variance increases.
The odds $h/(1-h)$ have density $z \mapsto (1+z)^{-2}$ on the positive half-line, survival
probability $(1+t)^{-1}$ for $t \ge 0$, and infinite first moment.

The sample size and residual precision are positive. The calibration and model
prior are restricted to positive total included variance; this excludes empty
models and models whose included covariates all have zero variance. Covariates
are centered but need not be orthogonal. The uniform parameter is the ratio of
expected variances, not the expectation of actual PVE. The source's description
of the induced PVE prior as roughly flat is qualitative, without a stated error
bound; the exact uniform-law conclusion below concerns the calibrated proxy.

Source: Y. Guan and M. Stephens, “Bayesian variable selection regression for
genome-wide association studies and other large-scale problems”, The Annals of
Applied Statistics 5 (2011), 1780–1815, https://doi.org/10.1214/11-AOAS455,
§2.1, equations (2.9)–(2.13), and §3.2. -/
public theorem_wanted pve_calibrated_effect_size_prior
    {n p : ℕ} (X : Matrix (Fin n) (Fin p) ℝ) (hn : 0 < n)
    (hcentered : ∀ j, ∑ i, X i j = 0) (γ : Fin p → Bool)
    (τ : ℝ) (hτ : 0 < τ) (σa : ℝ≥0)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (β : Ω → Fin p → ℝ)
    (hβindep : iIndepFun (fun j ω => β ω j) P)
    (hβlaw : ∀ j, HasLaw (fun ω => β ω j)
      (if γ j then gaussianReal 0 (Real.toNNReal ((σa : ℝ) ^ 2 / τ))
        else Measure.dirac 0) P)
    {Ω' : Type*} [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (H : Ω' → ℝ) (G : Ω' → Fin p → Bool)
    (hH : MeasureTheory.pdf.IsUniform H (Set.Ioo 0 1) Q volume)
    (hG : Measurable G) (hHG : IndepFun H G Q)
    (hmodels : ∀ᵐ ω ∂Q, 0 < includedVariance X (G ω)) :
    Integrable (fun ω => relativeGeneticVariance X (β ω) τ) P ∧
    (∫ ω, relativeGeneticVariance X (β ω) τ ∂P) =
      (σa : ℝ) ^ 2 * includedVariance X γ ∧
    (∀ b : Fin p → ℝ,
      0 ≤ proportionVarianceExplained X b τ ∧ proportionVarianceExplained X b τ < 1) ∧
    (∀ h ∈ Set.Ioo (0 : ℝ) 1, 0 < includedVariance X γ →
      ((σa : ℝ) ^ 2 * includedVariance X γ /
          (1 + (σa : ℝ) ^ 2 * includedVariance X γ) = h ↔
        (σa : ℝ) ^ 2 = calibratedEffectVariance X γ h)) ∧
    (∀ (γ₁ γ₂ : Fin p → Bool) (h : ℝ), h ∈ Set.Ioo (0 : ℝ) 1 →
      0 < includedVariance X γ₁ → includedVariance X γ₁ < includedVariance X γ₂ →
      0 < calibratedEffectVariance X γ₂ h ∧
        calibratedEffectVariance X γ₂ h < calibratedEffectVariance X γ₁ h) ∧
    (∀ g : Fin p → Bool, 0 < includedVariance X g → 0 < Q {ω | G ω = g} →
      HasLaw (fun ω => calibratedEffectVariance X (G ω) (H ω))
        ((cond (volume : Measure ℝ) (Set.Ioo 0 1)).map
          (calibratedEffectVariance X g)) (cond Q {ω | G ω = g})) ∧
    MeasureTheory.pdf.IsUniform
      (fun ω => calibratedEffectVariance X (G ω) (H ω) * includedVariance X (G ω) /
        (1 + calibratedEffectVariance X (G ω) (H ω) * includedVariance X (G ω)))
      (Set.Ioo 0 1) Q volume ∧
    HasLaw (fun ω => H ω / (1 - H ω))
      (volume.withDensity uniformOddsDensity) Q ∧
    (∀ t : ℝ, 0 ≤ t → Q {ω | t < H ω / (1 - H ω)} =
      ENNReal.ofReal ((1 + t)⁻¹)) ∧
    (∫⁻ ω, ENNReal.ofReal (H ω / (1 - H ω)) ∂Q) = ∞

end WantedExt.Biology.PVECalibratedEffectSizePriorWanted
