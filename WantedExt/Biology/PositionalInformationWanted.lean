/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.PositionalInformation
public import MathlibExt.InformationTheory.ConditionalEntropy
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Probability.Distributions.Gaussian.Real

/-! # Positional information of a noisy morphogen readout -/

@[expose] public section

namespace WantedExt.Biology.PositionalInformationWanted

open Domains.Biology.Dynamics.PositionalInformation

open MeasureTheory
open scoped ENNReal ContDiff

/-- **Positional information as a nested density integral.** Let `μ` be the joint law of
embryonic position in `[0, L]` and a noisy, possibly multigene readout in `ℝ^k`, with normalized
measurable densities: the prior `pX` (possibly nonuniform), the conditional readout density
`pCond` and the readout marginal `marginalDensity k L pX pCond`. If `μ` is absolutely continuous
with respect to the product of its actual marginals and the stated integrability conditions hold,
then the mutual information `InformationTheory.measureMutualInformation μ`, in bits, is finite,
equals the nested density-ratio integral `densityInformation k L pX pCond`, and is nonnegative.

For a scalar Gaussian channel with a uniform prior, a smooth strictly monotone mean profile,
measurable positive noise, a nonzero derivative and log-integrability, the local positional error
`noise x / |deriv mean x|` is positive on `[0, L]`, its local Gaussian error entropy is integrable
on `[0, L]`, and `gaussianApproximation L mean noise` equals
$\log_2 L - \frac{1}{L} \int_0^L \log_2\bigl(\sqrt{2 \pi e}\, \sigma_x(x)\bigr)\, dx$, where
$\sigma_x(x)$ is `noise x / |deriv mean x|`. The approximation is intended for the regime
`noise x ≪ |deriv mean x| * L`; no small-noise cutoff or approximation-error bound is asserted, and
the approximation is not identified with the exact mutual information.

Source: J. O. Dubuis, G. Tkačik, E. F. Wieschaus, T. Gregor and W. Bialek,
"Positional information, in bits", PNAS 110(41) (2013), 16301–16308, Eqs. (1)–(4),
https://doi.org/10.1073/pnas.1315642110.

Source: G. Tkačik and T. Gregor, "The many bits of positional information", Development 148(2)
(2021), dev176065, Box 1, https://doi.org/10.1242/dev.176065. -/
public theorem_wanted positionalInformation_eq_densityIntegral (k : ℕ) (hk : 1 ≤ k)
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
    InformationTheory.measureMutualInformation μ ≠ ⊤ ∧
      (InformationTheory.measureMutualInformation μ).toReal = densityInformation k L pX pCond ∧
      0 ≤ densityInformation k L pX pCond ∧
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
            (Real.sqrt (2 * Real.pi * Real.exp 1) * positionalError mean noise x)

end WantedExt.Biology.PositionalInformationWanted
