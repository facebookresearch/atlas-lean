/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.LDPSpeed
public import MathlibExt.Probability.SampleEmpiricalMeasure
public import MathlibExt.Probability.Distributions.Semicircle
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# The Gaussian β-ensemble and its logarithmic-energy rate function

For `β > 0`, the Gaussian `β`-ensemble on `ℝ^N` with density proportional to
`∏_{i<j} |λᵢ - λⱼ|^β exp(-(β N / 4) ∑ λᵢ²)`, the empirical spectral measure of a point of `ℝ^N`,
the nonnegative logarithmic-energy kernel `log |x - y|⁻¹ + (x² + y²)/4 - (1/2 - log 2)`, and the
Ben Arous–Guionnet rate function `I_β(μ) = (β/2) ∫∫ g dμ dμ - (β/8 + (β/2) log 2)` written with it.

Source: A. Guionnet, "Large deviations and stochastic calculus for large random matrices",
*Probability Surveys* 1 (2004), 72–172, arXiv:math/0409277, formula (3.1.1), the law `Q^N_β` and
the proof of Theorem 3.1.
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal
open MathlibExt.Probability.LargeDeviationPrinciple MathlibExt.Probability.SampleEmpiricalMeasure

namespace MathlibExt.Probability.BenArousGuionnetWanted

/-- The unnormalised density `∏_{i<j} |λᵢ - λⱼ|^β exp(-(β N / 4) ∑ λᵢ²)` of the Gaussian
`β`-ensemble on `ℝ^N` (Guionnet's survey, the law `Q^N_β` before Theorem 3.1). -/
noncomputable def betaEnsembleWeight (β : ℝ) (N : ℕ) (x : Fin N → ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((∏ i, ∏ j ∈ Finset.univ.filter (fun j => i < j), |x i - x j| ^ β) *
    Real.exp (-(β * N / 4) * ∑ i, x i ^ 2))

/-- **The Gaussian `β`-ensemble**: for `β > 0`, the probability law on `ℝ^N` with density
proportional to `∏_{i<j} |λᵢ - λⱼ|^β exp(-(β N / 4) ∑ λᵢ²)`. For `β = 1, 2, 4` it is the joint law
of the eigenvalues of the Gaussian orthogonal, unitary and symplectic ensembles (Guionnet,
*Probability Surveys* 1 (2004), formula (3.1.1) and the law `Q^N_β`). The condition `β > 0`
makes the normalising integral finite and positive: for `β ≤ 0` and `N ≥ 1` it is infinite, and
the normalised measure would be zero. -/
noncomputable def betaEnsemble (β : ℝ) (_hβ : 0 < β) (N : ℕ) : Measure (Fin N → ℝ) :=
  (∫⁻ x, betaEnsembleWeight β N x)⁻¹ • volume.withDensity (betaEnsembleWeight β N)

/-- **Empirical spectral measure** `L_N = N⁻¹ ∑_{i<N} δ_{λᵢ}` of a point `λ ∈ ℝ^N`, as a probability
measure on `ℝ` (for `N = 0` it is `δ₀`, a convention irrelevant to asymptotics). -/
noncomputable def spectralEmpiricalMeasure (N : ℕ) (x : Fin N → ℝ) : ProbabilityMeasure ℝ :=
  sampleEmpiricalMeasure (fun i => if h : i < N then x ⟨i, h⟩ else 0) N

/-- The logarithmic-energy kernel `log |x - y|⁻¹ + (x² + y²)/4 - (1/2 - log 2) ≥ 0`, equal to `∞`
on the diagonal. -/
noncomputable def logEnergyKernel (x y : ℝ) : ℝ≥0∞ :=
  if x = y then ⊤ else
    ENNReal.ofReal (Real.log |x - y|⁻¹ + (x ^ 2 + y ^ 2) / 4 - (1 / 2 - Real.log 2))

/-- **The Ben Arous–Guionnet rate function**
`I_β(μ) = (β/4) ∫ x² dμ - (β/2) ∫∫ log |x - y| dμ dμ - 3β/8`, written as
`(β/2) ∫∫ g dμ dμ - (β/8 + (β/2) log 2)` with the nonnegative kernel `g = logEnergyKernel` (see the
module docstring for the derivation). -/
noncomputable def benArousGuionnetRate (β : ℝ) (μ : ProbabilityMeasure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (β / 2) * ∫⁻ x, ∫⁻ y, logEnergyKernel x y ∂(μ : Measure ℝ) ∂(μ : Measure ℝ) -
    ENNReal.ofReal (β / 8 + β / 2 * Real.log 2)

end MathlibExt.Probability.BenArousGuionnetWanted
