/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Mean allele age including fixation under recurrent mutation -/

@[expose] public section

namespace WantedExt.Biology.MeanAgeIncludingFixationWanted

open Set Filter MeasureTheory
open MathlibExt.Biology.PopulationGenetics.Diffusion
open scoped Topology

/-- The infinitesimal variance `p(1 - p)/(2 N_e)` per generation of the neutral Wright–Fisher
diffusion at effective population size `N_e`. -/
noncomputable def mutationVariance (N_e p : ℝ) : ℝ :=
  p * (1 - p) / (2 * N_e)

/-- With `k = 4 N_e v` and `a(z) = z(1 - z)/(2 N_e)`, the kernel
`2(1 - (1 - min(p, z))^(1 - k)) / ((1 - k) a(z) (1 - z)^(-k))`, which for `N_e > 0`, `v > 0`
and `4 N_e v < 1` is the Green function of `Y ↦ (1/2) a(p) Y''(p) - v p Y'(p)` with `Y(0) = 0`
and `Y'(1)` finite; for `p ∈ [0, 1]` and `z ∈ (0, 1)`. -/
noncomputable def mutationGreen (N_e v p z : ℝ) : ℝ :=
  let k := 4 * N_e * v
  2 * (1 - (1 - min p z) ^ (1 - k)) /
    ((1 - k) * mutationVariance N_e z * (1 - z) ^ (-k))

/-- The Green integral of a forcing function `K`. -/
noncomputable def mutationPotential (N_e v : ℝ) (K : ℝ → ℝ) (p : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, mutationGreen N_e v p z * K z

/-- The kernel convolution `F_x(p)` used in the mean allele-age ratio. -/
noncomputable def mutationAgeConvolution (N_e v x p : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, mutationGreen N_e v p z * mutationGreen N_e v z x

/-- **Mean age including fixation under recurrent mutation.** For real `N_e > 0` and
`v > 0` with `k = 4 N_e v < 1`, the per-generation drift is `b(p) = -v p` and the variance
is `mutationVariance N_e p`. The kernel `mutationGreen` inverts the negative diffusion
generator for every continuous forcing on `[0, 1]`, with value zero at the lower boundary
and a finite derivative at the upper boundary. Finiteness is expressed by a one-sided
derivative and the finite limit of the interior derivatives. The integrals are integrable,
and the convolution-to-kernel ratio has the stated limit as the initial frequency tends
to zero from above. The age is measured in generations and includes periods at fixation
before loss at zero.

Sources: T. Maruyama, "The age of an allele in a finite population", Genetical Research
23 (1974), 137–143, equations (2)–(7) and (12), https://doi.org/10.1017/S0016672300014750;
T. Maruyama and M. Kimura, "Moments for sum of an arbitrary function of gene frequency
along a stochastic path of gene frequency change", PNAS 72 (1975), 1602–1604,
equations (4), (5), (8), (13)–(15) and (17), https://doi.org/10.1073/pnas.72.4.1602. -/
public theorem_wanted meanAgeIncludingFixation
    (N_e v : ℝ) (hN_e : 0 < N_e) (hv : 0 < v) (hk : 4 * N_e * v < 1) :
    let k := 4 * N_e * v
    (∀ (K : ℝ → ℝ), ContinuousOn K (Icc 0 1) →
      (∀ p ∈ Icc (0 : ℝ) 1,
        IntervalIntegrable (fun z => mutationGreen N_e v p z * K z) volume 0 1) ∧
      ContinuousOn (mutationPotential N_e v K) (Icc 0 1) ∧
      DifferentiableOn ℝ (mutationPotential N_e v K) (Ioo 0 1) ∧
      DifferentiableOn ℝ (deriv (mutationPotential N_e v K)) (Ioo 0 1) ∧
      (∀ p ∈ Ioo (0 : ℝ) 1,
        diffusionGenerator (fun q => -v * q) (mutationVariance N_e)
          (mutationPotential N_e v K) p + K p = 0) ∧
      mutationPotential N_e v K 0 = 0 ∧
      (∃ d : ℝ, HasDerivWithinAt (mutationPotential N_e v K) d (Icc 0 1) 1 ∧
        Tendsto (deriv (mutationPotential N_e v K)) (𝓝[<] 1) (𝓝 d))) ∧
    (∀ x ∈ Ioo (0 : ℝ) 1,
      (∀ p ∈ Ioo (0 : ℝ) 1,
        IntervalIntegrable
          (fun z => mutationGreen N_e v p z * mutationGreen N_e v z x) volume 0 1) ∧
      IntervalIntegrable
        (fun ξ : ℝ => (1 - (1 - ξ) ^ (1 - k)) / (ξ * (1 - ξ) ^ (1 - k)))
        volume 0 x ∧
      IntervalIntegrable (fun ξ : ℝ => 1 / (ξ * (1 - ξ) ^ (1 - k))) volume x 1 ∧
      Tendsto (fun p => mutationAgeConvolution N_e v x p / mutationGreen N_e v p x)
        (𝓝[>] 0)
        (𝓝 (4 * N_e / (1 - k) *
          ((∫ ξ in (0 : ℝ)..x,
              (1 - (1 - ξ) ^ (1 - k)) / (ξ * (1 - ξ) ^ (1 - k))) +
            (1 - (1 - x) ^ (1 - k)) *
              ∫ ξ in x..1, 1 / (ξ * (1 - ξ) ^ (1 - k))))))

end WantedExt.Biology.MeanAgeIncludingFixationWanted
