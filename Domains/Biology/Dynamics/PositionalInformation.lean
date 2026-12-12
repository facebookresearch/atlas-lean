/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Positional information of a noisy morphogen readout: densities and approximations

For embryonic position in `[0, L]` with prior density `pX` and a conditional readout density
`pCond`: the marginal readout density, the nested density-ratio information integral in bits,
the product of the marginals of a joint law, the linearized positional error of a scalar
readout, the differential entropy of a centered Gaussian error, and the small-noise Gaussian
approximation to positional information.

Source: J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek,
"Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4),
https://doi.org/10.1073/pnas.1315642110.
-/

@[expose] public section

namespace Domains.Biology.Dynamics.PositionalInformation

open MeasureTheory

/-- **Marginal readout density.** `∫ x in [0, L], pCond x g * pX x`: the conditional density at
`g` averaged over position with weight `pX` on `[0, L]`. -/
noncomputable def marginalDensity (k : ℕ) (L : ℝ) (pX : ℝ → ℝ)
    (pCond : ℝ → (Fin k → ℝ) → ℝ) (g : Fin k → ℝ) : ℝ :=
  ∫ x in Set.Icc 0 L, pCond x g * pX x

/-- **Nested density-ratio information integral.**
`∫ x in [0, L], pX x * ∫ g, pCond x g * log₂ (pCond x g / marginalDensity k L pX pCond g)`,
with `log₂ 0 = 0` and division by zero giving `0`. -/
noncomputable def densityInformation (k : ℕ) (L : ℝ) (pX : ℝ → ℝ)
    (pCond : ℝ → (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ x in Set.Icc 0 L, pX x *
    ∫ g, pCond x g * Real.logb 2 (pCond x g / marginalDensity k L pX pCond g)

/-- **Product of the position and readout marginals of a joint law.** The product of the images
of `μ` under the two projections. -/
noncomputable def productMarginals (k : ℕ) (μ : ProbabilityMeasure (ℝ × (Fin k → ℝ))) :
    Measure (ℝ × (Fin k → ℝ)) :=
  (μ.toMeasure.map Prod.fst).prod (μ.toMeasure.map Prod.snd)

/-- **Linearized positional error of a noisy readout.** `noise x / |deriv mean x|`, which is `0`
where the derivative of `mean` vanishes. -/
noncomputable def positionalError (mean noise : ℝ → ℝ) (x : ℝ) : ℝ :=
  noise x / |deriv mean x|

/-- **Differential entropy, in bits, of a centered Gaussian error.** The differential entropy in
bits of a centered Gaussian error with standard deviation `σ`. The intended use requires `σ > 0`. -/
noncomputable def localGaussianErrorEntropy (σ : ℝ) : ℝ :=
  -∫ y, Real.logb 2 (ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ y)
    ∂ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- **Small-noise Gaussian approximation to positional information.**
`log₂ L - (1/L) * ∫ x in [0, L], localGaussianErrorEntropy (positionalError mean noise x)`. -/
noncomputable def gaussianApproximation (L : ℝ) (mean noise : ℝ → ℝ) : ℝ :=
  Real.logb 2 L - (1 / L) *
    ∫ x in Set.Icc 0 L, localGaussianErrorEntropy (positionalError mean noise x)

end Domains.Biology.Dynamics.PositionalInformation
