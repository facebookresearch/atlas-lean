/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.ConditionalEntropy
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Positional information of a noisy morphogen readout -/

@[expose] public section

namespace WantedExt.Biology.PositionalInformationWanted

open MeasureTheory
open scoped ENNReal ContDiff

/-- The readout density obtained by averaging the conditional density over position. -/
noncomputable def marginalDensity (k : ℕ) (L : ℝ) (pX : ℝ → ℝ)
    (pCond : ℝ → (Fin k → ℝ) → ℝ) (g : Fin k → ℝ) : ℝ :=
  ∫ x in Set.Icc 0 L, pCond x g * pX x

/-- The nested density-ratio integral in bits. -/
noncomputable def densityInformation (k : ℕ) (L : ℝ) (pX : ℝ → ℝ)
    (pCond : ℝ → (Fin k → ℝ) → ℝ) : ℝ :=
  ∫ x in Set.Icc 0 L, pX x *
    ∫ g, pCond x g * Real.logb 2 (pCond x g / marginalDensity k L pX pCond g)

/-- The product of the actual position and readout marginals. -/
noncomputable def productMarginals (k : ℕ) (μ : ProbabilityMeasure (ℝ × (Fin k → ℝ))) :
    Measure (ℝ × (Fin k → ℝ)) :=
  (μ.toMeasure.map Prod.fst).prod (μ.toMeasure.map Prod.snd)

/-- Local positional standard deviation obtained by linearizing the mean profile. -/
noncomputable def positionalError (mean noise : ℝ → ℝ) (x : ℝ) : ℝ :=
  noise x / |deriv mean x|

/-- Differential entropy in bits of a centered Gaussian error with standard deviation `σ`.
The intended use requires `σ > 0`. -/
noncomputable def localGaussianErrorEntropy (σ : ℝ) : ℝ :=
  -∫ y, Real.logb 2 (ProbabilityTheory.gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ y)
    ∂ProbabilityTheory.gaussianReal 0 ⟨σ ^ 2, sq_nonneg σ⟩

/-- Uniform-position entropy minus the average local Gaussian error entropy. -/
noncomputable def gaussianApproximation (L : ℝ) (mean noise : ℝ → ℝ) : ℝ :=
  Real.logb 2 L - (1 / L) *
    ∫ x in Set.Icc 0 L, localGaussianErrorEntropy (positionalError mean noise x)

/-- Positional information is the finite Shannon mutual information, in bits, between embryonic
position and a noisy, possibly multigene readout. Its defining data are a real value equal to
`InformationTheory.measureMutualInformation` and to the nested density-ratio integral, together
with finiteness and nonnegativity. The normalized measurable densities represent the joint law
and its actual marginals; the prior may be nonuniform. Absolute continuity and integrability
make the finite density-integral interpretation applicable.

For a scalar Gaussian channel with a uniform prior and a smooth strictly monotone mean profile,
the local positional error is `noise x / |deriv mean x|`. The defining conditions also include
the displayed formula for `gaussianApproximation`. Positive noise, a nonzero derivative and
log-integrability are explicit regularity conditions for division, logarithms and finite
integrals. The formula defines an approximation intended for the regime
`noise x ≪ |deriv mean x| * L`; the sources specify neither a numerical small-noise cutoff nor
an approximation-error bound, so no such bound is asserted. The approximation is not identified
with the exact mutual information.

Sources: J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek,
"Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4),
https://doi.org/10.1073/pnas.1315642110; G. Tkačik and T. Gregor,
"The many bits of positional information", Development 148(2) (2021), dev176065, Box 1,
https://doi.org/10.1242/dev.176065. -/
public def_wanted positionalInformation (k : ℕ) (hk : 1 ≤ k)
    (L : ℝ) (hL : 0 < L) (pX : ℝ → ℝ) (pCond : ℝ → (Fin k → ℝ) → ℝ)
    (μ : ProbabilityMeasure (ℝ × (Fin k → ℝ)))
    (hpX : Measurable pX)
    (hpCond : Measurable (fun z : ℝ × (Fin k → ℝ) => pCond z.1 z.2))
    (hpX_nonneg : ∀ x ∈ Set.Icc 0 L, 0 ≤ pX x)
    (hpCond_nonneg : ∀ x ∈ Set.Icc 0 L, ∀ g, 0 ≤ pCond x g)
    (hPrior_integrable : IntegrableOn pX (Set.Icc 0 L))
    (hPrior_normalized : ∫ x in Set.Icc 0 L, pX x = 1)
    (hConditional_normalized : ∀ x ∈ Set.Icc 0 L,
      Integrable (pCond x) volume ∧ ∫ g, pCond x g = 1)
    (hJoint : μ.toMeasure = ((volume.restrict (Set.Icc 0 L)).prod volume).withDensity
      (fun z => ENNReal.ofReal (pX z.1 * pCond z.1 z.2)))
    (hPrior : μ.toMeasure.map Prod.fst = (volume.restrict (Set.Icc 0 L)).withDensity
      (fun x => ENNReal.ofReal (pX x)))
    (hMarginal : μ.toMeasure.map Prod.snd = volume.withDensity
      (fun g => ENNReal.ofReal (marginalDensity k L pX pCond g)))
    (hAC : μ.toMeasure ≪ productMarginals k μ)
    (hLLR : Integrable (MeasureTheory.llr μ.toMeasure (productMarginals k μ)) μ.toMeasure)
    (hInformation_integrable : Integrable
      (fun z : ℝ × (Fin k → ℝ) => pX z.1 * pCond z.1 z.2 *
        Real.logb 2 (pCond z.1 z.2 / marginalDensity k L pX pCond z.2))
      ((volume.restrict (Set.Icc 0 L)).prod volume))
    (hInner_integrable : ∀ᵐ x ∂volume.restrict (Set.Icc 0 L), Integrable
      (fun g => pCond x g * Real.logb 2 (pCond x g / marginalDensity k L pX pCond g)) volume) :
    {I : ℝ // InformationTheory.measureMutualInformation μ ≠ ⊤ ∧
      I = (InformationTheory.measureMutualInformation μ).toReal ∧
      I = densityInformation k L pX pCond ∧
      0 ≤ I ∧
      ∀ (mean noise : ℝ → ℝ),
        k = 1 →
        (∀ x ∈ Set.Icc 0 L, pX x = 1 / L) →
        ContDiff ℝ ∞ mean →
        (StrictMonoOn mean (Set.Icc 0 L) ∨ StrictAntiOn mean (Set.Icc 0 L)) →
        Measurable noise →
        (∀ x ∈ Set.Icc 0 L, 0 < noise x) →
        (∀ x ∈ Set.Icc 0 L, deriv mean x ≠ 0) →
        (∀ x ∈ Set.Icc 0 L, ∀ g : ℝ, pCond x (fun _ => g) =
          ProbabilityTheory.gaussianPDFReal (mean x) ⟨noise x ^ 2, sq_nonneg (noise x)⟩ g) →
        IntegrableOn (fun x => Real.logb 2
          (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean noise x)) (Set.Icc 0 L) →
        (∀ x ∈ Set.Icc 0 L, 0 < positionalError mean noise x) ∧
        IntegrableOn (fun x => localGaussianErrorEntropy (positionalError mean noise x))
          (Set.Icc 0 L) ∧
        gaussianApproximation L mean noise =
          Real.logb 2 L - (1 / L) * ∫ x in Set.Icc 0 L, Real.logb 2
            (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean noise x)}

end WantedExt.Biology.PositionalInformationWanted
